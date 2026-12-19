import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7507 : Forces 13 101 7 [1,0,0,0,3,0,0,5,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d320c51e5962882),(1,p 0x19316a324a504d11cc51a4922082),(1,p 0x19316a264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step36397 : Forces 13 101 9 [1,6,0,0,3,0,0,5,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step76980 : Forces 13 101 10 [1,6,8,0,3,0,0,5,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step76981 : Forces 13 101 10 [1,6,8,9,3,0,0,5,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step137038 : Forces 13 101 11 [1,6,8,0,3,9,0,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step137039 : Forces 13 101 11 [1,6,8,10,3,9,0,5,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step137040 : Forces 13 101 11 [1,6,8,0,3,9,10,5,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step137041 : Forces 13 101 11 [1,6,8,0,3,9,0,5,10,4,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step137042 : Forces 13 101 11 [1,6,8,0,3,9,0,5,0,4,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step76982 : Forces 13 101 10 [1,6,8,0,3,9,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step137038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137039⟩, True.intro⟩, True.intro⟩, step137040⟩, True.intro⟩, step137041⟩, True.intro⟩, step137042⟩, True.intro⟩
  decide +kernel

theorem step76983 : Forces 13 101 10 [1,6,8,0,3,0,9,5,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step76984 : Forces 13 101 10 [1,6,8,0,3,0,0,5,9,4,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step76985 : Forces 13 101 10 [1,6,8,0,3,0,0,5,0,4,9,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step36398 : Forces 13 101 9 [1,6,8,0,3,0,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step76980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76981⟩, True.intro⟩, step76982⟩, step76983⟩, True.intro⟩, step76984⟩, True.intro⟩, step76985⟩, True.intro⟩
  decide +kernel

theorem step36399 : Forces 13 101 9 [1,6,0,8,3,0,0,5,0,4,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c989415448314418834518828c2),(527,p 0x64c5a8c98941344831439882c518828c2),(526,p 0x316b1e318c)] ?_
  decide +kernel

theorem step76986 : Forces 13 101 10 [1,6,0,0,3,8,0,5,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step137043 : Forces 13 101 11 [1,6,9,0,3,8,0,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step137044 : Forces 13 101 11 [1,6,9,10,3,8,0,5,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step137045 : Forces 13 101 11 [1,6,9,0,3,8,10,5,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step137046 : Forces 13 101 11 [1,6,9,0,3,8,0,5,10,4,0,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step137047 : Forces 13 101 11 [1,6,9,0,3,8,0,5,0,4,10,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step76987 : Forces 13 101 10 [1,6,9,0,3,8,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step137043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137044⟩, True.intro⟩, True.intro⟩, step137045⟩, True.intro⟩, step137046⟩, True.intro⟩, step137047⟩, True.intro⟩
  decide +kernel

theorem step76988 : Forces 13 101 10 [1,6,0,9,3,8,0,5,0,4,0,2] [] Required := by
  refine priced 84 [(2,p 0x3262d464c4a0c94730a39449c834618830c2),(5,p 0x3262d464c4a0a90730839441c834618830c2)] ?_
  decide +kernel

theorem step76989 : Forces 13 101 10 [1,6,0,0,3,8,9,5,0,4,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step76990 : Forces 13 101 10 [1,6,0,0,3,8,0,5,9,4,0,2] [] Required := by
  refine priced 10001 [(588,p 0x3262d4316918b41528e612728f34618830c2),(654,p 0x19316a18b4911ce60e728d1c318818c2),(65,p 0x3262d42d690e738b1c318818c2),(262,p 0x19316a0e73891c318818c2)] ?_
  decide +kernel

theorem step76991 : Forces 13 101 10 [1,6,0,0,3,8,0,5,0,4,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step36400 : Forces 13 101 9 [1,6,0,0,3,8,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step76986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76987⟩, step76988⟩, True.intro⟩, True.intro⟩, step76989⟩, True.intro⟩, step76990⟩, True.intro⟩, step76991⟩, True.intro⟩
  decide +kernel

theorem step76992 : Forces 13 101 10 [1,6,0,0,3,0,8,5,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step137048 : Forces 13 101 11 [1,6,9,0,3,0,8,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step137049 : Forces 13 101 11 [1,6,9,10,3,0,8,5,0,4,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step137050 : Forces 13 101 11 [1,6,9,0,3,10,8,5,0,4,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step137051 : Forces 13 101 11 [1,6,9,0,3,0,8,5,10,4,0,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step137052 : Forces 13 101 11 [1,6,9,0,3,0,8,5,0,4,10,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step76993 : Forces 13 101 10 [1,6,9,0,3,0,8,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step137048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137049⟩, True.intro⟩, step137050⟩, True.intro⟩, True.intro⟩, step137051⟩, True.intro⟩, step137052⟩, True.intro⟩
  decide +kernel

theorem step76994 : Forces 13 101 10 [1,6,0,9,3,0,8,5,0,4,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2),(1,p 0x62d6)] ?_
  decide +kernel

theorem step76995 : Forces 13 101 10 [1,6,0,0,3,9,8,5,0,4,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step76996 : Forces 13 101 10 [1,6,0,0,3,0,8,5,9,4,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step76997 : Forces 13 101 10 [1,6,0,0,3,0,8,5,0,4,9,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step36401 : Forces 13 101 9 [1,6,0,0,3,0,8,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step76992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76993⟩, step76994⟩, True.intro⟩, step76995⟩, True.intro⟩, True.intro⟩, step76996⟩, True.intro⟩, step76997⟩, True.intro⟩
  decide +kernel

theorem step36402 : Forces 13 101 9 [1,6,0,0,3,0,0,5,8,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d231682a992628f2c518828c2),(834,p 0x19316a1e68c628b1c318818c2)] ?_
  decide +kernel

theorem step76998 : Forces 13 101 10 [1,6,0,0,3,0,0,5,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step76999 : Forces 13 101 10 [1,6,9,0,3,0,0,5,0,4,8,2] [] Required := by
  refine priced 9998 [(833,p 0xc98941544831468c41852082902),(1667,p 0x1294913463142108)] ?_
  decide +kernel

theorem step77000 : Forces 13 101 10 [1,6,0,9,3,0,0,5,0,4,8,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step77001 : Forces 13 101 10 [1,6,0,0,3,9,0,5,0,4,8,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step77002 : Forces 13 101 10 [1,6,0,0,3,0,9,5,0,4,8,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step77003 : Forces 13 101 10 [1,6,0,0,3,0,0,5,9,4,8,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step36403 : Forces 13 101 9 [1,6,0,0,3,0,0,5,0,4,8,2] [] Required := by
  refine splitGap ?_ step76998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76999⟩, step77000⟩, True.intro⟩, step77001⟩, step77002⟩, True.intro⟩, step77003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16332 : Forces 13 101 8 [1,6,0,0,3,0,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step36397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36398⟩, step36399⟩, True.intro⟩, step36400⟩, step36401⟩, True.intro⟩, step36402⟩, True.intro⟩, step36403⟩, True.intro⟩
  decide +kernel

theorem step7508 : Forces 13 101 7 [1,6,0,0,3,0,0,5,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step16332
  decide +kernel

theorem step16333 : Forces 13 101 8 [1,0,6,0,3,0,0,5,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step77004 : Forces 13 101 10 [1,7,6,0,3,0,0,5,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step77005 : Forces 13 101 10 [1,7,6,9,3,0,0,5,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step137053 : Forces 13 101 11 [1,7,6,0,3,9,0,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step137054 : Forces 13 101 11 [1,7,6,10,3,9,0,5,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step137055 : Forces 13 101 11 [1,7,6,0,3,9,10,5,0,4,0,2] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8c94940a49c68c41852082902),(1429,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step137056 : Forces 13 101 11 [1,7,6,0,3,9,0,5,10,4,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step137057 : Forces 13 101 11 [1,7,6,0,3,9,0,5,0,4,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step77006 : Forces 13 101 10 [1,7,6,0,3,9,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step137053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137054⟩, True.intro⟩, True.intro⟩, step137055⟩, True.intro⟩, step137056⟩, True.intro⟩, step137057⟩, True.intro⟩
  decide +kernel

theorem step77007 : Forces 13 101 10 [1,7,6,0,3,0,9,5,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step77008 : Forces 13 101 10 [1,7,6,0,3,0,0,5,9,4,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step77009 : Forces 13 101 10 [1,7,6,0,3,0,0,5,0,4,9,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step36404 : Forces 13 101 9 [1,7,6,0,3,0,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step77004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77005⟩, True.intro⟩, step77006⟩, step77007⟩, True.intro⟩, step77008⟩, True.intro⟩, step77009⟩, True.intro⟩
  decide +kernel

theorem step16334 : Forces 13 101 8 [1,7,6,0,3,0,0,5,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step36404
  decide +kernel

theorem step16335 : Forces 13 101 8 [1,0,6,7,3,0,0,5,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c989417549314418820c31a3082),(104,p 0x64c5a8c98941754931439881cc31a3082),(48,p 0x64c5a8c98941754831439881cc31a3082),(19,p 0x64c5a8c98941744831439881cc3162882),(200,p 0x64c5a8c989417448314318818c3162882),(200,p 0x64c5a8c989415448314318818c3162882),(19,p 0x64c5a8c969415448314318818c3162882),(19,p 0x3262d464b4a08a2398a18c4162882),(57,p 0x19316a325a504511cc5122082),(38,p 0x19316a3252504511cc5122082),(19,p 0x19316a2a525045118c5122082),(915,p 0x64c5a8525244f18c50e1882)] ?_
  decide +kernel

theorem step36405 : Forces 13 101 9 [1,0,6,0,3,7,0,5,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step213667 : Forces 13 101 12 [1,8,6,0,3,7,0,5,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step213668 : Forces 13 101 12 [1,8,6,11,3,7,0,5,0,4,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step213669 : Forces 13 101 12 [1,8,6,0,3,7,11,5,0,4,0,2] [] Required := by
  refine priced 10005 [(455,p 0x19316a326250292712930949488e41862083102),(1477,p 0x3262d45494a02908),(113,p 0xc98b5094a42908)] ?_
  decide +kernel

theorem step213670 : Forces 13 101 12 [1,8,6,0,3,7,0,5,11,4,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step213671 : Forces 13 101 12 [1,8,6,0,3,7,0,5,0,4,11,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step137058 : Forces 13 101 11 [1,8,6,0,3,7,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step213667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213668⟩, True.intro⟩, True.intro⟩, step213669⟩, True.intro⟩, step213670⟩, True.intro⟩, step213671⟩, True.intro⟩
  decide +kernel

theorem step77010 : Forces 13 101 10 [1,8,6,0,3,7,0,5,0,4,0,2] [] Required := by
  refine advance 4 6 ?_ step137058
  decide +kernel

theorem step36406 : Forces 13 101 9 [1,8,6,0,3,7,0,5,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step77010
  decide +kernel

theorem step36407 : Forces 13 101 9 [1,0,6,8,3,7,0,5,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step36408 : Forces 13 101 9 [1,0,6,0,3,7,8,5,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step36409 : Forces 13 101 9 [1,0,6,0,3,7,0,5,8,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step36410 : Forces 13 101 9 [1,0,6,0,3,7,0,5,0,4,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step16336 : Forces 13 101 8 [1,0,6,0,3,7,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step36405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36406⟩, True.intro⟩, step36407⟩, True.intro⟩, True.intro⟩, step36408⟩, True.intro⟩, step36409⟩, True.intro⟩, step36410⟩, True.intro⟩
  decide +kernel

theorem step36411 : Forces 13 101 9 [1,0,6,0,3,0,7,5,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step137059 : Forces 13 101 11 [1,8,6,0,3,0,7,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step137060 : Forces 13 101 11 [1,8,6,10,3,0,7,5,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step137061 : Forces 13 101 11 [1,8,6,0,3,10,7,5,0,4,0,2] [] Required := by
  refine priced 10008 [(75,p 0x19316a326250312714930a49488e41872083902),(149,p 0x19316a326250312714930a49488e41862083102),(75,p 0x19316a326250292714930a49488e41862083102),(1791,p 0x3262d45494a03108)] ?_
  decide +kernel

theorem step137062 : Forces 13 101 11 [1,8,6,0,3,0,7,5,10,4,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step137063 : Forces 13 101 11 [1,8,6,0,3,0,7,5,0,4,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step77011 : Forces 13 101 10 [1,8,6,0,3,0,7,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step137059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137060⟩, True.intro⟩, step137061⟩, True.intro⟩, True.intro⟩, step137062⟩, True.intro⟩, step137063⟩, True.intro⟩
  decide +kernel

theorem step36412 : Forces 13 101 9 [1,8,6,0,3,0,7,5,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step77011
  decide +kernel

theorem step36413 : Forces 13 101 9 [1,0,6,8,3,0,7,5,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step36414 : Forces 13 101 9 [1,0,6,0,3,8,7,5,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step36415 : Forces 13 101 9 [1,0,6,0,3,0,7,5,8,4,0,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step36416 : Forces 13 101 9 [1,0,6,0,3,0,7,5,0,4,8,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step16337 : Forces 13 101 8 [1,0,6,0,3,0,7,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step36411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36412⟩, True.intro⟩, step36413⟩, True.intro⟩, step36414⟩, True.intro⟩, True.intro⟩, step36415⟩, True.intro⟩, step36416⟩, True.intro⟩
  decide +kernel

theorem step16338 : Forces 13 101 8 [1,0,6,0,3,0,0,5,7,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682ea92629120831a3082),(104,p 0x64c5a862d231682ea92628f1c831a3082),(48,p 0x64c5a862d231682ea90628f1c831a3082),(19,p 0x64c5a862d231682e890628f1c83162882),(200,p 0x64c5a862d231682e890628d1883162882),(200,p 0x64c5a862d231682a890628d1883162882),(19,p 0x64c5a862d22d682a890628d1883162882),(19,p 0x64c5a862d22d682288e628d1483162882),(57,p 0x64c5a862d22d682288e628b1483122082),(38,p 0x3262d431692288e628b1483122082),(19,p 0x19316a2288c628b1483122082),(915,p 0x19316a2278c628910830e1882)] ?_
  decide +kernel

theorem step36417 : Forces 13 101 9 [1,0,6,0,3,0,0,5,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step36418 : Forces 13 101 9 [1,8,6,0,3,0,0,5,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step36419 : Forces 13 101 9 [1,0,6,8,3,0,0,5,0,4,7,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step36420 : Forces 13 101 9 [1,0,6,0,3,8,0,5,0,4,7,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step36421 : Forces 13 101 9 [1,0,6,0,3,0,8,5,0,4,7,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step36422 : Forces 13 101 9 [1,0,6,0,3,0,0,5,8,4,7,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step16339 : Forces 13 101 8 [1,0,6,0,3,0,0,5,0,4,7,2] [] Required := by
  refine splitGap ?_ step36417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36418⟩, True.intro⟩, step36419⟩, True.intro⟩, step36420⟩, step36421⟩, True.intro⟩, step36422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7509 : Forces 13 101 7 [1,0,6,0,3,0,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step16333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16334⟩, True.intro⟩, step16335⟩, True.intro⟩, step16336⟩, step16337⟩, True.intro⟩, step16338⟩, True.intro⟩, step16339⟩, True.intro⟩
  decide +kernel

theorem step7510 : Forces 13 101 7 [1,0,0,6,3,0,0,5,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51931282a89062883106962882)] ?_
  decide +kernel

theorem step16340 : Forces 13 101 8 [1,0,0,0,3,6,0,5,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step137064 : Forces 13 101 11 [1,7,0,0,3,6,0,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step213672 : Forces 13 101 12 [1,7,10,0,3,6,0,5,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step213673 : Forces 13 101 12 [1,7,10,11,3,6,0,5,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step213674 : Forces 13 101 12 [1,7,10,0,3,6,11,5,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step213675 : Forces 13 101 12 [1,7,10,0,3,6,0,5,11,4,0,2] [] Required := by
  refine priced 28 [(2,p 0x19316a18b48c5a0a94730939478c41862083102),(1,p 0x64c5a888e73073942908)] ?_
  decide +kernel

theorem step213676 : Forces 13 101 12 [1,7,10,0,3,6,0,5,0,4,11,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step137065 : Forces 13 101 11 [1,7,10,0,3,6,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step213672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213673⟩, True.intro⟩, True.intro⟩, step213674⟩, True.intro⟩, step213675⟩, True.intro⟩, step213676⟩, True.intro⟩
  decide +kernel

theorem step137066 : Forces 13 101 11 [1,7,0,10,3,6,0,5,0,4,0,2] [] Required := by
  refine priced 21 [(1,p 0x3262d464c4a0a92730839441c834618830c2),(1,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step137067 : Forces 13 101 11 [1,7,0,0,3,6,10,5,0,4,0,2] [] Required := by
  refine priced 10008 [(75,p 0x3262d464c4a0624e29261492913c718838c2),(149,p 0x3262d464c4a0624e29261492913c618830c2),(75,p 0x3262d464c4a0524e29261492913c618830c2),(1791,p 0x64c5a8a92940d1c318818c2)] ?_
  decide +kernel

theorem step137068 : Forces 13 101 11 [1,7,0,0,3,6,0,5,10,4,0,2] [] Required := by
  refine priced 9997 [(714,p 0x3262d4316918b41528e612728f34618830c2),(357,p 0x19316a16b4911ce60e728b1c318818c2),(358,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step213677 : Forces 13 101 12 [1,7,0,0,3,6,0,5,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step379017 : Forces 13 101 14 [1,7,11,0,3,6,0,5,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step379018 : Forces 13 101 14 [1,7,11,13,3,6,0,5,0,4,10,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step379019 : Forces 13 101 14 [1,7,11,0,3,6,13,5,0,4,10,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step379020 : Forces 13 101 14 [1,7,11,0,3,6,0,5,13,4,10,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step306287 : Forces 13 101 13 [1,7,11,0,3,6,0,5,0,4,10,2] [] Required := by
  refine splitGap ?_ step379017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379018⟩, True.intro⟩, True.intro⟩, step379019⟩, True.intro⟩, step379020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213678 : Forces 13 101 12 [1,7,11,0,3,6,0,5,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step306287
  decide +kernel

theorem step213679 : Forces 13 101 12 [1,7,0,11,3,6,0,5,0,4,10,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step213680 : Forces 13 101 12 [1,7,0,0,3,6,11,5,0,4,10,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step213681 : Forces 13 101 12 [1,7,0,0,3,6,0,5,11,4,10,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step137069 : Forces 13 101 11 [1,7,0,0,3,6,0,5,0,4,10,2] [] Required := by
  refine splitGap ?_ step213677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213678⟩, step213679⟩, True.intro⟩, True.intro⟩, step213680⟩, True.intro⟩, step213681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77012 : Forces 13 101 10 [1,7,0,0,3,6,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step137064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137065⟩, step137066⟩, True.intro⟩, True.intro⟩, step137067⟩, True.intro⟩, step137068⟩, True.intro⟩, step137069⟩, True.intro⟩
  decide +kernel

theorem step36423 : Forces 13 101 9 [1,7,0,0,3,6,0,5,0,4,0,2] [] Required := by
  refine advance 4 6 ?_ step77012
  decide +kernel

theorem step16341 : Forces 13 101 8 [1,7,0,0,3,6,0,5,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step36423
  decide +kernel

theorem step36424 : Forces 13 101 9 [1,0,7,0,3,6,0,5,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step36425 : Forces 13 101 9 [1,8,7,0,3,6,0,5,0,4,0,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step36426 : Forces 13 101 9 [1,0,7,8,3,6,0,5,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step36427 : Forces 13 101 9 [1,0,7,0,3,6,8,5,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step36428 : Forces 13 101 9 [1,0,7,0,3,6,0,5,8,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step36429 : Forces 13 101 9 [1,0,7,0,3,6,0,5,0,4,8,2] [] Required := by
  refine priced 40 [(1,p 0xc98941524e610728d1883162882),(1,p 0xc98941320e610728d1883162882),(4,p 0xb94941120e610728d14830e1882),(4,p 0xa1082)] ?_
  decide +kernel

theorem step16342 : Forces 13 101 8 [1,0,7,0,3,6,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step36424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36425⟩, True.intro⟩, step36426⟩, True.intro⟩, True.intro⟩, step36427⟩, True.intro⟩, step36428⟩, True.intro⟩, step36429⟩, True.intro⟩
  decide +kernel

theorem step16343 : Forces 13 101 8 [1,0,0,7,3,6,0,5,0,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step16344 : Forces 13 101 8 [1,0,0,0,3,6,7,5,0,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464c4a04a4e25261e5962882),(834,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step16345 : Forces 13 101 8 [1,0,0,0,3,6,0,5,7,4,0,2] [] Required := by
  refine priced 10002 [(75,p 0x64c5a862d231682a49cc20e51e6962882),(298,p 0x64c5a862d231682a49cc20e51e5962882),(75,p 0x64c5a862d231682649cc20e51e5962882),(74,p 0x64c5a862d231682641cc20e51e5962882),(299,p 0x64c5a862d231682641cc20e51a5962882),(75,p 0x3262d431692241cc20e51a5961882),(149,p 0x19316a2239cc1ce51a38e1882),(373,p 0x19316a2239cc1ce51638e1882),(149,p 0xc98b50f1ce61638e1882),(75,p 0x3262d41ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step16346 : Forces 13 101 8 [1,0,0,0,3,6,0,5,0,4,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step7511 : Forces 13 101 7 [1,0,0,0,3,6,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step16340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16341⟩, step16342⟩, step16343⟩, True.intro⟩, True.intro⟩, step16344⟩, True.intro⟩, step16345⟩, True.intro⟩, step16346⟩, True.intro⟩
  decide +kernel

theorem step16347 : Forces 13 101 8 [1,0,0,0,3,0,6,5,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939320c51e5962882),(1,p 0xc98b51925281293911cc51a4922082),(1,p 0x64c5a8992940f18c51638e1882)] ?_
  decide +kernel

theorem step77013 : Forces 13 101 10 [1,7,0,0,3,0,6,5,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step137070 : Forces 13 101 11 [1,7,9,0,3,0,6,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step137071 : Forces 13 101 11 [1,7,9,10,3,0,6,5,0,4,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d464a4a0524e4483143188),(1,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step137072 : Forces 13 101 11 [1,7,9,0,3,10,6,5,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step137073 : Forces 13 101 11 [1,7,9,0,3,0,6,5,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step137074 : Forces 13 101 11 [1,7,9,0,3,0,6,5,0,4,10,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step77014 : Forces 13 101 10 [1,7,9,0,3,0,6,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step137070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137071⟩, True.intro⟩, step137072⟩, True.intro⟩, True.intro⟩, step137073⟩, True.intro⟩, step137074⟩, True.intro⟩
  decide +kernel

theorem step77015 : Forces 13 101 10 [1,7,0,9,3,0,6,5,0,4,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2),(1,p 0x62d6)] ?_
  decide +kernel

theorem step77016 : Forces 13 101 10 [1,7,0,0,3,9,6,5,0,4,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step77017 : Forces 13 101 10 [1,7,0,0,3,0,6,5,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step77018 : Forces 13 101 10 [1,7,0,0,3,0,6,5,0,4,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step36430 : Forces 13 101 9 [1,7,0,0,3,0,6,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step77013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77014⟩, step77015⟩, True.intro⟩, step77016⟩, True.intro⟩, True.intro⟩, step77017⟩, True.intro⟩, step77018⟩, True.intro⟩
  decide +kernel

theorem step16348 : Forces 13 101 8 [1,7,0,0,3,0,6,5,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step36430
  decide +kernel

theorem step36431 : Forces 13 101 9 [1,0,7,0,3,0,6,5,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step137075 : Forces 13 101 11 [1,8,7,0,3,0,6,5,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step137076 : Forces 13 101 11 [1,8,7,10,3,0,6,5,0,4,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d464a4a0524e4483143188),(1,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step137077 : Forces 13 101 11 [1,8,7,0,3,10,6,5,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step137078 : Forces 13 101 11 [1,8,7,0,3,0,6,5,10,4,0,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step137079 : Forces 13 101 11 [1,8,7,0,3,0,6,5,0,4,10,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step77019 : Forces 13 101 10 [1,8,7,0,3,0,6,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step137075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137076⟩, True.intro⟩, step137077⟩, True.intro⟩, True.intro⟩, step137078⟩, True.intro⟩, step137079⟩, True.intro⟩
  decide +kernel

theorem step36432 : Forces 13 101 9 [1,8,7,0,3,0,6,5,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step77019
  decide +kernel

theorem step36433 : Forces 13 101 9 [1,0,7,8,3,0,6,5,0,4,0,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step36434 : Forces 13 101 9 [1,0,7,0,3,8,6,5,0,4,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step36435 : Forces 13 101 9 [1,0,7,0,3,0,6,5,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step77020 : Forces 13 101 10 [1,0,7,0,3,0,6,5,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step77021 : Forces 13 101 10 [1,9,7,0,3,0,6,5,0,4,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step77022 : Forces 13 101 10 [1,0,7,9,3,0,6,5,0,4,8,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step77023 : Forces 13 101 10 [1,0,7,0,3,9,6,5,0,4,8,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step77024 : Forces 13 101 10 [1,0,7,0,3,0,6,5,9,4,8,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step36436 : Forces 13 101 9 [1,0,7,0,3,0,6,5,0,4,8,2] [] Required := by
  refine splitGap ?_ step77020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77021⟩, True.intro⟩, step77022⟩, True.intro⟩, step77023⟩, True.intro⟩, True.intro⟩, step77024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16349 : Forces 13 101 8 [1,0,7,0,3,0,6,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step36431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36432⟩, True.intro⟩, step36433⟩, True.intro⟩, step36434⟩, True.intro⟩, True.intro⟩, step36435⟩, True.intro⟩, step36436⟩, True.intro⟩
  decide +kernel

theorem step16350 : Forces 13 101 8 [1,0,0,7,3,0,6,5,0,4,0,2] [] Required := by
  refine priced 50 [(2,p 0x64c5a8c98940c49c99062883106962882),(1,p 0x64c5a8c94940a49c89062883106962882),(2,p 0x64c5a8c94940a49c89062883105962882),(1,p 0x64c5a848a1082),(4,p 0x316b0a1082)] ?_
  decide +kernel

theorem step16351 : Forces 13 101 8 [1,0,0,0,3,7,6,5,0,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464c4a04a4e25261e5962882),(834,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step16352 : Forces 13 101 8 [1,0,0,0,3,0,6,5,7,4,0,2] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step16353 : Forces 13 101 8 [1,0,0,0,3,0,6,5,0,4,7,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step7512 : Forces 13 101 7 [1,0,0,0,3,0,6,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step16347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16348⟩, step16349⟩, step16350⟩, True.intro⟩, step16351⟩, True.intro⟩, True.intro⟩, step16352⟩, True.intro⟩, step16353⟩, True.intro⟩
  decide +kernel

theorem step7513 : Forces 13 101 7 [1,0,0,0,3,0,0,5,6,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d320c51e5962882),(1,p 0x64c5a862d24d11cc51a4922082),(1,p 0x3262d444f18c51638e1882)] ?_
  decide +kernel

theorem step16354 : Forces 13 101 8 [1,0,0,0,3,0,0,5,0,4,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step16355 : Forces 13 101 8 [1,7,0,0,3,0,0,5,0,4,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step77025 : Forces 13 101 10 [1,0,7,0,3,0,0,5,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step77026 : Forces 13 101 10 [1,9,7,0,3,0,0,5,0,4,6,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step77027 : Forces 13 101 10 [1,0,7,9,3,0,0,5,0,4,6,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step77028 : Forces 13 101 10 [1,0,7,0,3,9,0,5,0,4,6,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step213682 : Forces 13 101 12 [1,0,7,0,3,0,9,5,0,4,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step213683 : Forces 13 101 12 [1,11,7,0,3,0,9,5,0,4,6,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step213684 : Forces 13 101 12 [1,0,7,11,3,0,9,5,0,4,6,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step213685 : Forces 13 101 12 [1,0,7,0,3,11,9,5,0,4,6,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step213686 : Forces 13 101 12 [1,0,7,0,3,0,9,5,11,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step137080 : Forces 13 101 11 [1,0,7,0,3,0,9,5,0,4,6,2] [] Required := by
  refine splitGap ?_ step213682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213683⟩, True.intro⟩, step213684⟩, True.intro⟩, step213685⟩, True.intro⟩, True.intro⟩, step213686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77029 : Forces 13 101 10 [1,0,7,0,3,0,9,5,0,4,6,2] [] Required := by
  refine advance 9 11 ?_ step137080
  decide +kernel

theorem step77030 : Forces 13 101 10 [1,0,7,0,3,0,0,5,9,4,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step36437 : Forces 13 101 9 [1,0,7,0,3,0,0,5,0,4,6,2] [] Required := by
  refine splitGap ?_ step77025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77026⟩, True.intro⟩, step77027⟩, True.intro⟩, step77028⟩, step77029⟩, True.intro⟩, step77030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16356 : Forces 13 101 8 [1,0,7,0,3,0,0,5,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step36437
  decide +kernel

theorem step16357 : Forces 13 101 8 [1,0,0,7,3,0,0,5,0,4,6,2] [] Required := by
  refine collision 3 5 9 11 10 ?_
  decide +kernel

theorem step16358 : Forces 13 101 8 [1,0,0,0,3,7,0,5,0,4,6,2] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step16359 : Forces 13 101 8 [1,0,0,0,3,0,7,5,0,4,6,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step16360 : Forces 13 101 8 [1,0,0,0,3,0,0,5,7,4,6,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step7514 : Forces 13 101 7 [1,0,0,0,3,0,0,5,0,4,6,2] [] Required := by
  refine splitGap ?_ step16354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16355⟩, step16356⟩, step16357⟩, True.intro⟩, step16358⟩, step16359⟩, True.intro⟩, step16360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2967 : Forces 13 101 6 [1,0,0,0,3,0,0,5,0,4,0,2] [] Required := by
  refine splitGap ?_ step7507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7508⟩, step7509⟩, step7510⟩, True.intro⟩, step7511⟩, step7512⟩, True.intro⟩, step7513⟩, True.intro⟩, step7514⟩, True.intro⟩
  decide +kernel

theorem step2968 : Forces 13 101 6 [1,0,0,0,3,0,0,0,5,4,0,2] [] Required := by
  refine priced 10006 [(53,p 0x19316a18b49965528c51e79e3882),(158,p 0x19316a18b49955528c51e69a3082),(105,p 0x19316a18b49554f1cc51a5962882),(1105,p 0x19316a18b4954cf1cc51a58e1882),(158,p 0x19316a18b4954cf1cc51658e1882),(53,p 0x739c38a1082)] ?_
  decide +kernel

end Pure13L101
