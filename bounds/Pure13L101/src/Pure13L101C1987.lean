import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47042 : Forces 13 101 9 [3,1,0,7,6,0,0,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831439882c518828c2),(1,p 0xc98b5194d3447314318824418820c2),(1,p 0x64c5a89a689e318a1c318818c2)] ?_
  decide +kernel

theorem step47043 : Forces 13 101 9 [3,1,8,7,6,0,0,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534c83143988),(1,p 0xc98b5194d34473143188),(1,p 0x64c5a89a689e318a)] ?_
  decide +kernel

theorem step47044 : Forces 13 101 9 [3,1,0,7,6,8,0,0,0,5,0,2] [] Required := by
  refine priced 10003 [(556,p 0x64c5a8cb2a92730839441c834618830c2),(370,p 0x64c5a8caa990730839439c82c518828c2),(185,p 0x19316a2a89e39cc),(370,p 0x64c5a8aa239ce),(186,p 0x64c5a89a239ce)] ?_
  decide +kernel

theorem step96478 : Forces 13 101 10 [3,1,0,7,6,0,8,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step96479 : Forces 13 101 10 [3,1,9,7,6,0,8,0,0,5,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step96480 : Forces 13 101 10 [3,1,0,7,6,9,8,0,0,5,0,2] [] Required := by
  refine priced 9998 [(370,p 0x3262d46592907128308414420834618828c2),(741,p 0x19316a32a928388418420a2c518820c2),(370,p 0x19316a2a4210)] ?_
  decide +kernel

theorem step96481 : Forces 13 101 10 [3,1,0,7,6,0,8,9,0,5,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step96482 : Forces 13 101 10 [3,1,0,7,6,0,8,0,9,5,0,2] [] Required := by
  refine priced 10000 [(556,p 0x3262d431692e520e4c831439882c518828c2),(555,p 0x3262d431692a520e44831439882c518828c2),(556,p 0xc5ac318c)] ?_
  decide +kernel

theorem step161452 : Forces 13 101 11 [3,1,0,7,6,0,8,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step161453 : Forces 13 101 11 [3,1,10,7,6,0,8,0,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step161454 : Forces 13 101 11 [3,1,0,7,6,10,8,0,0,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step161455 : Forces 13 101 11 [3,1,0,7,6,0,8,10,0,5,9,2] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831441882c518828c2),(370,p 0x64a4a04a4e44831439882c518828c2),(370,p 0x318c)] ?_
  decide +kernel

theorem step161456 : Forces 13 101 11 [3,1,0,7,6,0,8,0,10,5,9,2] [] Required := by
  refine priced 9999 [(833,p 0x32520e44831439882c518828c2),(278,p 0x2a4a0e44731439882c518828c2),(1389,p 0x318c)] ?_
  decide +kernel

theorem step96483 : Forces 13 101 10 [3,1,0,7,6,0,8,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step161452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161453⟩, True.intro⟩, True.intro⟩, step161454⟩, True.intro⟩, step161455⟩, step161456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47045 : Forces 13 101 9 [3,1,0,7,6,0,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96479⟩, True.intro⟩, True.intro⟩, step96480⟩, True.intro⟩, step96481⟩, step96482⟩, True.intro⟩, step96483⟩, True.intro⟩
  decide +kernel

theorem step47046 : Forces 13 101 9 [3,1,0,7,6,0,0,8,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c989415448314418834618828c2),(1,p 0x64c5a8c98941544831439882c518828c2),(1,p 0x316b1e318c)] ?_
  decide +kernel

theorem step47047 : Forces 13 101 9 [3,1,0,7,6,0,0,0,8,5,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step47048 : Forces 13 101 9 [3,1,0,7,6,0,0,0,0,5,8,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step20517 : Forces 13 101 8 [3,1,0,7,6,0,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step47042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47043⟩, True.intro⟩, True.intro⟩, step47044⟩, step47045⟩, step47046⟩, step47047⟩, True.intro⟩, step47048⟩, True.intro⟩
  decide +kernel

theorem step47049 : Forces 13 101 9 [3,1,0,0,6,7,0,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step47050 : Forces 13 101 9 [3,1,8,0,6,7,0,0,0,5,0,2] [] Required := by
  refine priced 10004 [(698,p 0x64c5a8cb2a92730839478c41862083102),(930,p 0x3262d45513c73982108),(349,p 0x316b2689e39cc),(116,p 0x9a239ce),(349,p 0x2239ce)] ?_
  decide +kernel

theorem step96484 : Forces 13 101 10 [3,1,0,8,6,7,0,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step96485 : Forces 13 101 10 [3,1,9,8,6,7,0,0,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step96486 : Forces 13 101 10 [3,1,0,8,6,7,9,0,0,5,0,2] [] Required := by
  refine priced 9998 [(370,p 0x3262d46592907128308414420834618828c2),(741,p 0x19316a32a928388418420a2c518820c2),(370,p 0x19316a2a4210)] ?_
  decide +kernel

theorem step96487 : Forces 13 101 10 [3,1,0,8,6,7,0,9,0,5,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step96488 : Forces 13 101 10 [3,1,0,8,6,7,0,0,9,5,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step96489 : Forces 13 101 10 [3,1,0,8,6,7,0,0,0,5,9,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step47051 : Forces 13 101 9 [3,1,0,8,6,7,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96486⟩, step96487⟩, step96488⟩, True.intro⟩, step96489⟩, True.intro⟩
  decide +kernel

theorem step96490 : Forces 13 101 10 [3,1,0,0,6,7,8,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step96491 : Forces 13 101 10 [3,1,9,0,6,7,8,0,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step96492 : Forces 13 101 10 [3,1,0,9,6,7,8,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step96493 : Forces 13 101 10 [3,1,0,0,6,7,8,9,0,5,0,2] [] Required := by
  refine priced 9998 [(270,p 0x3262d464c4a05a4e292612929134618830c2),(541,p 0x64c5a8a94940d24418818c2),(811,p 0x64c5a8a92940d1c318818c2),(540,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step161457 : Forces 13 101 11 [3,1,0,0,6,7,8,0,9,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step161458 : Forces 13 101 11 [3,1,10,0,6,7,8,0,9,5,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step161459 : Forces 13 101 11 [3,1,0,10,6,7,8,0,9,5,0,2] [] Required := by
  refine priced 10002 [(741,p 0xc98b50c5a4a948389418420a2c518828c2),(1111,p 0x3262d42d6926420e1c318818c2)] ?_
  decide +kernel

theorem step161460 : Forces 13 101 11 [3,1,0,0,6,7,8,10,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step161461 : Forces 13 101 11 [3,1,0,0,6,7,8,0,9,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step96494 : Forces 13 101 10 [3,1,0,0,6,7,8,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step161457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161458⟩, step161459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161460⟩, True.intro⟩, True.intro⟩, step161461⟩, True.intro⟩
  decide +kernel

theorem step96495 : Forces 13 101 10 [3,1,0,0,6,7,8,0,0,5,9,2] [] Required := by
  refine priced 9999 [(833,p 0x655210710830d1c318818c2),(2500,p 0x2a890838d1c318818c2)] ?_
  decide +kernel

theorem step47052 : Forces 13 101 9 [3,1,0,0,6,7,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96491⟩, step96492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96493⟩, step96494⟩, True.intro⟩, step96495⟩, True.intro⟩
  decide +kernel

theorem step96496 : Forces 13 101 10 [3,1,0,0,6,7,0,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step96497 : Forces 13 101 10 [3,1,9,0,6,7,0,8,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step96498 : Forces 13 101 10 [3,1,0,9,6,7,0,8,0,5,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step96499 : Forces 13 101 10 [3,1,0,0,6,7,9,8,0,5,0,2] [] Required := by
  refine priced 9998 [(270,p 0x3262d464c4a05a4e292612929134618830c2),(541,p 0x64c5a8a94940d24418818c2),(811,p 0x64c5a8a92940d1c318818c2),(540,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step96500 : Forces 13 101 10 [3,1,0,0,6,7,0,8,9,5,0,2] [] Required := by
  refine priced 9999 [(370,p 0x3262d4316918b41524e610728d34618828c2),(741,p 0x3262d4316918b41524e610728d2c518820c2)] ?_
  decide +kernel

theorem step161462 : Forces 13 101 11 [3,1,0,0,6,7,0,8,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step161463 : Forces 13 101 11 [3,1,10,0,6,7,0,8,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step161464 : Forces 13 101 11 [3,1,0,10,6,7,0,8,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step161465 : Forces 13 101 11 [3,1,0,0,6,7,10,8,0,5,9,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step161466 : Forces 13 101 11 [3,1,0,0,6,7,0,8,10,5,9,2] [] Required := by
  refine priced 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step96501 : Forces 13 101 10 [3,1,0,0,6,7,0,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step161462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161463⟩, step161464⟩, True.intro⟩, True.intro⟩, step161465⟩, True.intro⟩, step161466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47053 : Forces 13 101 9 [3,1,0,0,6,7,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step96496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96497⟩, step96498⟩, True.intro⟩, True.intro⟩, step96499⟩, True.intro⟩, step96500⟩, True.intro⟩, step96501⟩, True.intro⟩
  decide +kernel

theorem step47054 : Forces 13 101 9 [3,1,0,0,6,7,0,0,8,5,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step47055 : Forces 13 101 9 [3,1,0,0,6,7,0,0,0,5,8,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step20518 : Forces 13 101 8 [3,1,0,0,6,7,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step47049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47050⟩, step47051⟩, True.intro⟩, True.intro⟩, step47052⟩, step47053⟩, step47054⟩, True.intro⟩, step47055⟩, True.intro⟩
  decide +kernel

theorem step47056 : Forces 13 101 9 [3,1,0,0,6,0,7,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step47057 : Forces 13 101 9 [3,1,8,0,6,0,7,0,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step96502 : Forces 13 101 10 [3,1,0,8,6,0,7,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step96503 : Forces 13 101 10 [3,1,9,8,6,0,7,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step161467 : Forces 13 101 11 [3,1,0,8,6,9,7,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step161468 : Forces 13 101 11 [3,1,10,8,6,9,7,0,0,5,0,2] [] Required := by
  refine collision 0 4 4 7 22 ?_
  decide +kernel

theorem step161469 : Forces 13 101 11 [3,1,0,8,6,9,7,10,0,5,0,2] [] Required := by
  refine priced 11 [(1,p 0x64c5a8c98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step161470 : Forces 13 101 11 [3,1,0,8,6,9,7,0,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step161471 : Forces 13 101 11 [3,1,0,8,6,9,7,0,0,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step96504 : Forces 13 101 10 [3,1,0,8,6,9,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step161467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161469⟩, step161470⟩, True.intro⟩, step161471⟩, True.intro⟩
  decide +kernel

theorem step96505 : Forces 13 101 10 [3,1,0,8,6,0,7,9,0,5,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step96506 : Forces 13 101 10 [3,1,0,8,6,0,7,0,9,5,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step96507 : Forces 13 101 10 [3,1,0,8,6,0,7,0,0,5,9,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step47058 : Forces 13 101 9 [3,1,0,8,6,0,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96503⟩, True.intro⟩, True.intro⟩, step96504⟩, True.intro⟩, step96505⟩, step96506⟩, True.intro⟩, step96507⟩, True.intro⟩
  decide +kernel

theorem step96508 : Forces 13 101 10 [3,1,0,0,6,8,7,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step96509 : Forces 13 101 10 [3,1,9,0,6,8,7,0,0,5,0,2] [] Required := by
  refine priced 10003 [(145,p 0x3262d4659290714830941478e41872083902),(346,p 0x3262d4659290714830941478c41862083102),(145,p 0x3262d4655250710830841478c41862083102),(1300,p 0xc98b51544841c2108)] ?_
  decide +kernel

theorem step96510 : Forces 13 101 10 [3,1,0,9,6,8,7,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step96511 : Forces 13 101 10 [3,1,0,0,6,8,7,9,0,5,0,2] [] Required := by
  refine priced 9998 [(270,p 0x3262d464c4a05a4e292612929134618830c2),(541,p 0x64c5a8a94940d24418818c2),(811,p 0x64c5a8a92940d1c318818c2),(540,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step96512 : Forces 13 101 10 [3,1,0,0,6,8,7,0,9,5,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step96513 : Forces 13 101 10 [3,1,0,0,6,8,7,0,0,5,9,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step47059 : Forces 13 101 9 [3,1,0,0,6,8,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step96508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96509⟩, step96510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96511⟩, step96512⟩, True.intro⟩, step96513⟩, True.intro⟩
  decide +kernel

theorem step96514 : Forces 13 101 10 [3,1,0,0,6,0,7,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step96515 : Forces 13 101 10 [3,1,9,0,6,0,7,8,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x64c5a852523c63142108)] ?_
  decide +kernel

theorem step96516 : Forces 13 101 10 [3,1,0,9,6,0,7,8,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step96517 : Forces 13 101 10 [3,1,0,0,6,9,7,8,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step96518 : Forces 13 101 10 [3,1,0,0,6,0,7,8,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step161472 : Forces 13 101 11 [3,1,0,0,6,0,7,8,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step161473 : Forces 13 101 11 [3,1,10,0,6,0,7,8,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step161474 : Forces 13 101 11 [3,1,0,10,6,0,7,8,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step161475 : Forces 13 101 11 [3,1,0,0,6,10,7,8,0,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step161476 : Forces 13 101 11 [3,1,0,0,6,0,7,8,10,5,9,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step96519 : Forces 13 101 10 [3,1,0,0,6,0,7,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step161472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161473⟩, step161474⟩, True.intro⟩, step161475⟩, True.intro⟩, True.intro⟩, step161476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47060 : Forces 13 101 9 [3,1,0,0,6,0,7,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step96514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96515⟩, step96516⟩, True.intro⟩, step96517⟩, True.intro⟩, True.intro⟩, step96518⟩, True.intro⟩, step96519⟩, True.intro⟩
  decide +kernel

theorem step96520 : Forces 13 101 10 [3,1,0,0,6,0,7,0,8,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step96521 : Forces 13 101 10 [3,1,9,0,6,0,7,0,8,5,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step96522 : Forces 13 101 10 [3,1,0,9,6,0,7,0,8,5,0,2] [] Required := by
  refine priced 10001 [(476,p 0x3262d4316932520e4c831439882c518828c2),(476,p 0x3262d431692a520e44731439882c518828c2),(477,p 0x3262d4316926420e3c731431881c318818c2)] ?_
  decide +kernel

theorem step161477 : Forces 13 101 11 [3,1,0,0,6,9,7,0,8,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step161478 : Forces 13 101 11 [3,1,10,0,6,9,7,0,8,5,0,2] [] Required := by
  refine priced 5002 [(278,p 0x19316a18b495290712830841478c41862082902),(833,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step161479 : Forces 13 101 11 [3,1,0,10,6,9,7,0,8,5,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step161480 : Forces 13 101 11 [3,1,0,0,6,9,7,10,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step161481 : Forces 13 101 11 [3,1,0,0,6,9,7,0,8,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step96523 : Forces 13 101 10 [3,1,0,0,6,9,7,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step161477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161478⟩, step161479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161480⟩, True.intro⟩, True.intro⟩, step161481⟩, True.intro⟩
  decide +kernel

theorem step96524 : Forces 13 101 10 [3,1,0,0,6,0,7,9,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step96525 : Forces 13 101 10 [3,1,0,0,6,0,7,0,8,5,9,2] [] Required := by
  refine priced 5 [(1,p 0x54941c78e628d24418818c2)] ?_
  decide +kernel

theorem step47061 : Forces 13 101 9 [3,1,0,0,6,0,7,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step96520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96521⟩, step96522⟩, True.intro⟩, step96523⟩, True.intro⟩, step96524⟩, True.intro⟩, True.intro⟩, step96525⟩, True.intro⟩
  decide +kernel

theorem step96526 : Forces 13 101 10 [3,1,0,0,6,0,7,0,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step96527 : Forces 13 101 10 [3,1,9,0,6,0,7,0,0,5,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step96528 : Forces 13 101 10 [3,1,0,9,6,0,7,0,0,5,8,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step96529 : Forces 13 101 10 [3,1,0,0,6,9,7,0,0,5,8,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step246587 : Forces 13 101 12 [3,1,0,0,6,0,7,9,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step246588 : Forces 13 101 12 [3,1,11,0,6,0,7,9,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step342765 : Forces 13 101 13 [3,1,0,11,6,0,7,9,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step342766 : Forces 13 101 13 [3,1,12,11,6,0,7,9,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430887 : Forces 13 101 15 [3,1,0,11,6,12,7,9,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430888 : Forces 13 101 15 [3,1,14,11,6,12,7,9,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430889 : Forces 13 101 15 [3,1,0,11,6,12,7,9,14,5,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step400784 : Forces 13 101 14 [3,1,0,11,6,12,7,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step430887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342767 : Forces 13 101 13 [3,1,0,11,6,12,7,9,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400784
  decide +kernel

theorem step342768 : Forces 13 101 13 [3,1,0,11,6,0,7,9,12,5,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step246589 : Forces 13 101 12 [3,1,0,11,6,0,7,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step342765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342766⟩, True.intro⟩, True.intro⟩, step342767⟩, True.intro⟩, True.intro⟩, step342768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342769 : Forces 13 101 13 [3,1,0,0,6,11,7,9,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step342770 : Forces 13 101 13 [3,1,12,0,6,11,7,9,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step342771 : Forces 13 101 13 [3,1,0,12,6,11,7,9,0,5,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step342772 : Forces 13 101 13 [3,1,0,0,6,11,7,9,12,5,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step246590 : Forces 13 101 12 [3,1,0,0,6,11,7,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step342769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342770⟩, step342771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246591 : Forces 13 101 12 [3,1,0,0,6,0,7,9,11,5,8,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step161482 : Forces 13 101 11 [3,1,0,0,6,0,7,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step246587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246588⟩, step246589⟩, True.intro⟩, step246590⟩, True.intro⟩, True.intro⟩, step246591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96530 : Forces 13 101 10 [3,1,0,0,6,0,7,9,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step161482
  decide +kernel

theorem step96531 : Forces 13 101 10 [3,1,0,0,6,0,7,0,9,5,8,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step47062 : Forces 13 101 9 [3,1,0,0,6,0,7,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step96526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96527⟩, step96528⟩, True.intro⟩, step96529⟩, True.intro⟩, step96530⟩, step96531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20519 : Forces 13 101 8 [3,1,0,0,6,0,7,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step47056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47057⟩, step47058⟩, True.intro⟩, step47059⟩, True.intro⟩, step47060⟩, step47061⟩, True.intro⟩, step47062⟩, True.intro⟩
  decide +kernel

theorem step47063 : Forces 13 101 9 [3,1,0,0,6,0,0,7,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step161483 : Forces 13 101 11 [3,1,8,0,6,0,0,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step161484 : Forces 13 101 11 [3,1,8,10,6,0,0,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step246592 : Forces 13 101 12 [3,1,8,0,6,10,0,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step246593 : Forces 13 101 12 [3,1,8,11,6,10,0,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step246594 : Forces 13 101 12 [3,1,8,0,6,10,11,7,0,5,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x64c5a8c94940a49c68a41852082902),(526,p 0x3262d45494a02108),(1579,p 0x5ad6)] ?_
  decide +kernel

theorem step246595 : Forces 13 101 12 [3,1,8,0,6,10,0,7,11,5,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step246596 : Forces 13 101 12 [3,1,8,0,6,10,0,7,0,5,11,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step161485 : Forces 13 101 11 [3,1,8,0,6,10,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step246592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step246593⟩, True.intro⟩, True.intro⟩, step246594⟩, True.intro⟩, step246595⟩, True.intro⟩, step246596⟩, True.intro⟩
  decide +kernel

theorem step161486 : Forces 13 101 11 [3,1,8,0,6,0,10,7,0,5,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x3262d464a4a0524e44831468a41852082902),(526,p 0x19316a2a4a503c63142108),(526,p 0xc5ac318c),(527,p 0xb5ac318c)] ?_
  decide +kernel

theorem step161487 : Forces 13 101 11 [3,1,8,0,6,0,0,7,10,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b4154c831468a41852082902)] ?_
  decide +kernel

theorem step161488 : Forces 13 101 11 [3,1,8,0,6,0,0,7,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step96532 : Forces 13 101 10 [3,1,8,0,6,0,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step161483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161484⟩, True.intro⟩, step161485⟩, step161486⟩, True.intro⟩, step161487⟩, True.intro⟩, step161488⟩, True.intro⟩
  decide +kernel

theorem step47064 : Forces 13 101 9 [3,1,8,0,6,0,0,7,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step96532
  decide +kernel

theorem step96533 : Forces 13 101 10 [3,1,0,8,6,0,0,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step96534 : Forces 13 101 10 [3,1,9,8,6,0,0,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step96535 : Forces 13 101 10 [3,1,0,8,6,9,0,7,0,5,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step96536 : Forces 13 101 10 [3,1,0,8,6,0,9,7,0,5,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step96537 : Forces 13 101 10 [3,1,0,8,6,0,0,7,9,5,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step96538 : Forces 13 101 10 [3,1,0,8,6,0,0,7,0,5,9,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step47065 : Forces 13 101 9 [3,1,0,8,6,0,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step96533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96534⟩, True.intro⟩, True.intro⟩, step96535⟩, step96536⟩, True.intro⟩, step96537⟩, True.intro⟩, step96538⟩, True.intro⟩
  decide +kernel

theorem step96539 : Forces 13 101 10 [3,1,0,0,6,8,0,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step246597 : Forces 13 101 12 [3,1,9,0,6,8,0,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step246598 : Forces 13 101 12 [3,1,9,11,6,8,0,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step342773 : Forces 13 101 13 [3,1,9,0,6,8,11,7,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step342774 : Forces 13 101 13 [3,1,9,12,6,8,11,7,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step342775 : Forces 13 101 13 [3,1,9,0,6,8,11,7,12,5,0,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step342776 : Forces 13 101 13 [3,1,9,0,6,8,11,7,0,5,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step246599 : Forces 13 101 12 [3,1,9,0,6,8,11,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step342773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step342774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342775⟩, True.intro⟩, step342776⟩, True.intro⟩
  decide +kernel

theorem step246600 : Forces 13 101 12 [3,1,9,0,6,8,0,7,11,5,0,2] [] Required := by
  refine priced 10003 [(741,p 0x19316a18b48c5a0a92730839468c41862083102),(1111,p 0x325ad44473982108)] ?_
  decide +kernel

theorem step246601 : Forces 13 101 12 [3,1,9,0,6,8,0,7,0,5,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step161489 : Forces 13 101 11 [3,1,9,0,6,8,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step246597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step246598⟩, True.intro⟩, True.intro⟩, step246599⟩, True.intro⟩, step246600⟩, True.intro⟩, step246601⟩, True.intro⟩
  decide +kernel

theorem step96540 : Forces 13 101 10 [3,1,9,0,6,8,0,7,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step161489
  decide +kernel

theorem step96541 : Forces 13 101 10 [3,1,0,9,6,8,0,7,0,5,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step161490 : Forces 13 101 11 [3,1,0,0,6,8,9,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step161491 : Forces 13 101 11 [3,1,10,0,6,8,9,7,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step161492 : Forces 13 101 11 [3,1,0,10,6,8,9,7,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step161493 : Forces 13 101 11 [3,1,0,0,6,8,9,7,10,5,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step161494 : Forces 13 101 11 [3,1,0,0,6,8,9,7,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step96542 : Forces 13 101 10 [3,1,0,0,6,8,9,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step161490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161491⟩, step161492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161493⟩, True.intro⟩, step161494⟩, True.intro⟩
  decide +kernel

theorem step96543 : Forces 13 101 10 [3,1,0,0,6,8,0,7,9,5,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step96544 : Forces 13 101 10 [3,1,0,0,6,8,0,7,0,5,9,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step47066 : Forces 13 101 9 [3,1,0,0,6,8,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step96539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96540⟩, step96541⟩, True.intro⟩, True.intro⟩, step96542⟩, True.intro⟩, step96543⟩, True.intro⟩, step96544⟩, True.intro⟩
  decide +kernel

theorem step96545 : Forces 13 101 10 [3,1,0,0,6,0,8,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step96546 : Forces 13 101 10 [3,1,9,0,6,0,8,7,0,5,0,2] [] Required := by
  refine priced 20 [(2,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x19316a2a4a503c63142108),(1,p 0x64c5a84a523c63142108)] ?_
  decide +kernel

theorem step96547 : Forces 13 101 10 [3,1,0,9,6,0,8,7,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step96548 : Forces 13 101 10 [3,1,0,0,6,9,8,7,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step96549 : Forces 13 101 10 [3,1,0,0,6,0,8,7,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step161495 : Forces 13 101 11 [3,1,0,0,6,0,8,7,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step161496 : Forces 13 101 11 [3,1,10,0,6,0,8,7,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step161497 : Forces 13 101 11 [3,1,0,10,6,0,8,7,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step161498 : Forces 13 101 11 [3,1,0,0,6,10,8,7,0,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step161499 : Forces 13 101 11 [3,1,0,0,6,0,8,7,10,5,9,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step96550 : Forces 13 101 10 [3,1,0,0,6,0,8,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step161495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161496⟩, step161497⟩, True.intro⟩, step161498⟩, True.intro⟩, True.intro⟩, step161499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47067 : Forces 13 101 9 [3,1,0,0,6,0,8,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step96545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96546⟩, step96547⟩, True.intro⟩, step96548⟩, True.intro⟩, True.intro⟩, step96549⟩, True.intro⟩, step96550⟩, True.intro⟩
  decide +kernel

theorem step47068 : Forces 13 101 9 [3,1,0,0,6,0,0,7,8,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d2316826990628f2c518828c2),(834,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step96551 : Forces 13 101 10 [3,1,0,0,6,0,0,7,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step96552 : Forces 13 101 10 [3,1,9,0,6,0,0,7,0,5,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step96553 : Forces 13 101 10 [3,1,0,9,6,0,0,7,0,5,8,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step96554 : Forces 13 101 10 [3,1,0,0,6,9,0,7,0,5,8,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step246602 : Forces 13 101 12 [3,1,0,0,6,0,9,7,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step246603 : Forces 13 101 12 [3,1,11,0,6,0,9,7,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step342777 : Forces 13 101 13 [3,1,0,11,6,0,9,7,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step342778 : Forces 13 101 13 [3,1,12,11,6,0,9,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430890 : Forces 13 101 15 [3,1,0,11,6,12,9,7,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430891 : Forces 13 101 15 [3,1,14,11,6,12,9,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430892 : Forces 13 101 15 [3,1,0,11,6,12,9,7,14,5,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step400785 : Forces 13 101 14 [3,1,0,11,6,12,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step430890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342779 : Forces 13 101 13 [3,1,0,11,6,12,9,7,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400785
  decide +kernel

theorem step342780 : Forces 13 101 13 [3,1,0,11,6,0,9,7,12,5,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step246604 : Forces 13 101 12 [3,1,0,11,6,0,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step342777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342778⟩, True.intro⟩, True.intro⟩, step342779⟩, True.intro⟩, True.intro⟩, step342780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342781 : Forces 13 101 13 [3,1,0,0,6,11,9,7,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step342782 : Forces 13 101 13 [3,1,12,0,6,11,9,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430893 : Forces 13 101 15 [3,1,0,12,6,11,9,7,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430894 : Forces 13 101 15 [3,1,14,12,6,11,9,7,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430895 : Forces 13 101 15 [3,1,0,12,6,11,9,7,14,5,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step400786 : Forces 13 101 14 [3,1,0,12,6,11,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step430893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342783 : Forces 13 101 13 [3,1,0,12,6,11,9,7,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400786
  decide +kernel

theorem step342784 : Forces 13 101 13 [3,1,0,0,6,11,9,7,12,5,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step246605 : Forces 13 101 12 [3,1,0,0,6,11,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step342781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342782⟩, step342783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246606 : Forces 13 101 12 [3,1,0,0,6,0,9,7,11,5,8,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step161500 : Forces 13 101 11 [3,1,0,0,6,0,9,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step246602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246603⟩, step246604⟩, True.intro⟩, step246605⟩, True.intro⟩, True.intro⟩, step246606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96555 : Forces 13 101 10 [3,1,0,0,6,0,9,7,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step161500
  decide +kernel

theorem step96556 : Forces 13 101 10 [3,1,0,0,6,0,0,7,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step47069 : Forces 13 101 9 [3,1,0,0,6,0,0,7,0,5,8,2] [] Required := by
  refine splitGap ?_ step96551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96552⟩, step96553⟩, True.intro⟩, step96554⟩, step96555⟩, True.intro⟩, step96556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20520 : Forces 13 101 8 [3,1,0,0,6,0,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step47063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47064⟩, step47065⟩, True.intro⟩, step47066⟩, step47067⟩, True.intro⟩, step47068⟩, True.intro⟩, step47069⟩, True.intro⟩
  decide +kernel

end Pure13L101
