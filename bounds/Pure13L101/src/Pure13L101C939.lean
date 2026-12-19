import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33160 : Forces 13 101 9 [1,3,0,0,6,0,0,0,5,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step33161 : Forces 13 101 9 [1,3,8,0,6,0,0,0,5,7,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step71192 : Forces 13 101 10 [1,3,0,8,6,0,0,0,5,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831439882c518828c2),(1,p 0x64c5a862d24d3447314318824418820c2),(1,p 0x19316a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step71193 : Forces 13 101 10 [1,3,9,8,6,0,0,0,5,7,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step129244 : Forces 13 101 11 [1,3,0,8,6,9,0,0,5,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step129245 : Forces 13 101 11 [1,3,10,8,6,9,0,0,5,7,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step203993 : Forces 13 101 12 [1,3,0,8,6,9,10,0,5,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step203994 : Forces 13 101 12 [1,3,11,8,6,9,10,0,5,7,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step203995 : Forces 13 101 12 [1,3,0,8,6,9,10,11,5,7,0,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step203996 : Forces 13 101 12 [1,3,0,8,6,9,10,0,5,7,11,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step129246 : Forces 13 101 11 [1,3,0,8,6,9,10,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step203993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203995⟩, True.intro⟩, True.intro⟩, step203996⟩, True.intro⟩
  decide +kernel

theorem step129247 : Forces 13 101 11 [1,3,0,8,6,9,0,10,5,7,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129248 : Forces 13 101 11 [1,3,0,8,6,9,0,0,5,7,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71194 : Forces 13 101 10 [1,3,0,8,6,9,0,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step129244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129246⟩, step129247⟩, True.intro⟩, True.intro⟩, step129248⟩, True.intro⟩
  decide +kernel

theorem step129249 : Forces 13 101 11 [1,3,0,8,6,0,9,0,5,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129250 : Forces 13 101 11 [1,3,10,8,6,0,9,0,5,7,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step203997 : Forces 13 101 12 [1,3,0,8,6,10,9,0,5,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step203998 : Forces 13 101 12 [1,3,11,8,6,10,9,0,5,7,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step203999 : Forces 13 101 12 [1,3,0,8,6,10,9,11,5,7,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step204000 : Forces 13 101 12 [1,3,0,8,6,10,9,0,5,7,11,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step129251 : Forces 13 101 11 [1,3,0,8,6,10,9,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step203997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203999⟩, True.intro⟩, True.intro⟩, step204000⟩, True.intro⟩
  decide +kernel

theorem step129252 : Forces 13 101 11 [1,3,0,8,6,0,9,10,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129253 : Forces 13 101 11 [1,3,0,8,6,0,9,0,5,7,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71195 : Forces 13 101 10 [1,3,0,8,6,0,9,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step129249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129250⟩, True.intro⟩, True.intro⟩, step129251⟩, True.intro⟩, step129252⟩, True.intro⟩, True.intro⟩, step129253⟩, True.intro⟩
  decide +kernel

theorem step71196 : Forces 13 101 10 [1,3,0,8,6,0,0,9,5,7,0,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step129254 : Forces 13 101 11 [1,3,0,8,6,0,0,0,5,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step129255 : Forces 13 101 11 [1,3,10,8,6,0,0,0,5,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step129256 : Forces 13 101 11 [1,3,0,8,6,10,0,0,5,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step129257 : Forces 13 101 11 [1,3,0,8,6,0,10,0,5,7,9,2] [] Required := by
  refine priced 9 [(1,p 0x32520e44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step129258 : Forces 13 101 11 [1,3,0,8,6,0,0,10,5,7,9,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step71197 : Forces 13 101 10 [1,3,0,8,6,0,0,0,5,7,9,2] [] Required := by
  refine splitGap ?_ step129254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129255⟩, True.intro⟩, True.intro⟩, step129256⟩, step129257⟩, step129258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33162 : Forces 13 101 9 [1,3,0,8,6,0,0,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step71192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71193⟩, True.intro⟩, True.intro⟩, step71194⟩, step71195⟩, step71196⟩, True.intro⟩, True.intro⟩, step71197⟩, True.intro⟩
  decide +kernel

theorem step71198 : Forces 13 101 10 [1,3,0,0,6,8,0,0,5,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step71199 : Forces 13 101 10 [1,3,9,0,6,8,0,0,5,7,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step129259 : Forces 13 101 11 [1,3,0,9,6,8,0,0,5,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step129260 : Forces 13 101 11 [1,3,10,9,6,8,0,0,5,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step204001 : Forces 13 101 12 [1,3,0,9,6,8,10,0,5,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204002 : Forces 13 101 12 [1,3,11,9,6,8,10,0,5,7,0,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step204003 : Forces 13 101 12 [1,3,0,9,6,8,10,11,5,7,0,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step204004 : Forces 13 101 12 [1,3,0,9,6,8,10,0,5,7,11,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step129261 : Forces 13 101 11 [1,3,0,9,6,8,10,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step204001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204003⟩, True.intro⟩, True.intro⟩, step204004⟩, True.intro⟩
  decide +kernel

theorem step129262 : Forces 13 101 11 [1,3,0,9,6,8,0,10,5,7,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step129263 : Forces 13 101 11 [1,3,0,9,6,8,0,0,5,7,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71200 : Forces 13 101 10 [1,3,0,9,6,8,0,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step129259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129261⟩, step129262⟩, True.intro⟩, True.intro⟩, step129263⟩, True.intro⟩
  decide +kernel

theorem step129264 : Forces 13 101 11 [1,3,0,0,6,8,9,0,5,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step129265 : Forces 13 101 11 [1,3,10,0,6,8,9,0,5,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step204005 : Forces 13 101 12 [1,3,0,10,6,8,9,0,5,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204006 : Forces 13 101 12 [1,3,11,10,6,8,9,0,5,7,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step204007 : Forces 13 101 12 [1,3,0,10,6,8,9,11,5,7,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step204008 : Forces 13 101 12 [1,3,0,10,6,8,9,0,5,7,11,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step129266 : Forces 13 101 11 [1,3,0,10,6,8,9,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step204005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204007⟩, True.intro⟩, True.intro⟩, step204008⟩, True.intro⟩
  decide +kernel

theorem step129267 : Forces 13 101 11 [1,3,0,0,6,8,9,10,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step129268 : Forces 13 101 11 [1,3,0,0,6,8,9,0,5,7,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71201 : Forces 13 101 10 [1,3,0,0,6,8,9,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step129264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129265⟩, step129266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129267⟩, True.intro⟩, True.intro⟩, step129268⟩, True.intro⟩
  decide +kernel

theorem step71202 : Forces 13 101 10 [1,3,0,0,6,8,0,9,5,7,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step71203 : Forces 13 101 10 [1,3,0,0,6,8,0,0,5,7,9,2] [] Required := by
  refine priced 10000 [(769,p 0x5511ce60e728d24318818c2),(769,p 0x5511ce60e728d1c318818c2),(770,p 0x54f1ce60e728d1c318818c2),(769,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step33163 : Forces 13 101 9 [1,3,0,0,6,8,0,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step71198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71199⟩, step71200⟩, True.intro⟩, True.intro⟩, step71201⟩, step71202⟩, True.intro⟩, True.intro⟩, step71203⟩, True.intro⟩
  decide +kernel

theorem step71204 : Forces 13 101 10 [1,3,0,0,6,0,8,0,5,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71205 : Forces 13 101 10 [1,3,9,0,6,0,8,0,5,7,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step129269 : Forces 13 101 11 [1,3,0,9,6,0,8,0,5,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129270 : Forces 13 101 11 [1,3,10,9,6,0,8,0,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step204009 : Forces 13 101 12 [1,3,0,9,6,10,8,0,5,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204010 : Forces 13 101 12 [1,3,11,9,6,10,8,0,5,7,0,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step204011 : Forces 13 101 12 [1,3,0,9,6,10,8,11,5,7,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step204012 : Forces 13 101 12 [1,3,0,9,6,10,8,0,5,7,11,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step129271 : Forces 13 101 11 [1,3,0,9,6,10,8,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step204009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204011⟩, True.intro⟩, True.intro⟩, step204012⟩, True.intro⟩
  decide +kernel

theorem step129272 : Forces 13 101 11 [1,3,0,9,6,0,8,10,5,7,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step129273 : Forces 13 101 11 [1,3,0,9,6,0,8,0,5,7,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71206 : Forces 13 101 10 [1,3,0,9,6,0,8,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step129269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129270⟩, True.intro⟩, True.intro⟩, step129271⟩, True.intro⟩, step129272⟩, True.intro⟩, True.intro⟩, step129273⟩, True.intro⟩
  decide +kernel

theorem step129274 : Forces 13 101 11 [1,3,0,0,6,9,8,0,5,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step204013 : Forces 13 101 12 [1,3,10,0,6,9,8,0,5,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step204014 : Forces 13 101 12 [1,3,10,11,6,9,8,0,5,7,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step204015 : Forces 13 101 12 [1,3,10,0,6,9,8,11,5,7,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step204016 : Forces 13 101 12 [1,3,10,0,6,9,8,0,5,7,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129275 : Forces 13 101 11 [1,3,10,0,6,9,8,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step204013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step204014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204015⟩, True.intro⟩, True.intro⟩, step204016⟩, True.intro⟩
  decide +kernel

theorem step204017 : Forces 13 101 12 [1,3,0,10,6,9,8,0,5,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204018 : Forces 13 101 12 [1,3,11,10,6,9,8,0,5,7,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step204019 : Forces 13 101 12 [1,3,0,10,6,9,8,11,5,7,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step204020 : Forces 13 101 12 [1,3,0,10,6,9,8,0,5,7,11,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step129276 : Forces 13 101 11 [1,3,0,10,6,9,8,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step204017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204019⟩, True.intro⟩, True.intro⟩, step204020⟩, True.intro⟩
  decide +kernel

theorem step129277 : Forces 13 101 11 [1,3,0,0,6,9,8,10,5,7,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129278 : Forces 13 101 11 [1,3,0,0,6,9,8,0,5,7,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71207 : Forces 13 101 10 [1,3,0,0,6,9,8,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step129274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129275⟩, step129276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129277⟩, True.intro⟩, True.intro⟩, step129278⟩, True.intro⟩
  decide +kernel

theorem step71208 : Forces 13 101 10 [1,3,0,0,6,0,8,9,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step129279 : Forces 13 101 11 [1,3,0,0,6,0,8,0,5,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step129280 : Forces 13 101 11 [1,3,10,0,6,0,8,0,5,7,9,2] [] Required := by
  refine priced 8 [(1,p 0x2a4a0e3c731458841842082102),(1,p 0x990838f1cc5162106)] ?_
  decide +kernel

theorem step129281 : Forces 13 101 11 [1,3,0,10,6,0,8,0,5,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step129282 : Forces 13 101 11 [1,3,0,0,6,10,8,0,5,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step129283 : Forces 13 101 11 [1,3,0,0,6,0,8,10,5,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step71209 : Forces 13 101 10 [1,3,0,0,6,0,8,0,5,7,9,2] [] Required := by
  refine splitGap ?_ step129279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129280⟩, step129281⟩, True.intro⟩, step129282⟩, True.intro⟩, step129283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33164 : Forces 13 101 9 [1,3,0,0,6,0,8,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step71204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71205⟩, step71206⟩, True.intro⟩, step71207⟩, True.intro⟩, step71208⟩, True.intro⟩, True.intro⟩, step71209⟩, True.intro⟩
  decide +kernel

theorem step33165 : Forces 13 101 9 [1,3,0,0,6,0,0,8,5,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step71210 : Forces 13 101 10 [1,3,0,0,6,0,0,0,5,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step71211 : Forces 13 101 10 [1,3,9,0,6,0,0,0,5,7,8,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step71212 : Forces 13 101 10 [1,3,0,9,6,0,0,0,5,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step71213 : Forces 13 101 10 [1,3,0,0,6,9,0,0,5,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step71214 : Forces 13 101 10 [1,3,0,0,6,0,9,0,5,7,8,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71215 : Forces 13 101 10 [1,3,0,0,6,0,0,9,5,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step33166 : Forces 13 101 9 [1,3,0,0,6,0,0,0,5,7,8,2] [] Required := by
  refine splitGap ?_ step71210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71211⟩, step71212⟩, True.intro⟩, step71213⟩, step71214⟩, step71215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14657 : Forces 13 101 8 [1,3,0,0,6,0,0,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step33160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33161⟩, step33162⟩, True.intro⟩, step33163⟩, step33164⟩, step33165⟩, True.intro⟩, True.intro⟩, step33166⟩, True.intro⟩
  decide +kernel

end Pure13L101
