## MOD-2: External crates

An external crate is identified by its `CrateId`. 
When imported via CLI directive `--dep` resolved via rules defined by the MOD-1 

### Design

#### Syntax

`use <extranl crate name>::x::..;` brings items of external crate into scope 

#### Compiler flags 

`--lib [External Crate Name] [Path to external crate]` allows compiler to build a lookup table for external crates.
Multiple usage of `--lib` is allowed. 

#### Deterministic resolution and ordering of external crates 

##### `CrateId` calculation

<whatever the formular is> 

+ what it enables with such shape 
  
+ What is bad about it and could change in MOD-3 or in comparison to other roadmap items

##### 
