import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37335 : Forces 13 101 9 [1,5,7,0,0,3,0,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62278a41852082902),(1,p 0xc98b5194d320e61e68841842082102),(1,p 0xc98b5134d11ce61a2908)] ?_
  decide +kernel

theorem step37336 : Forces 13 101 9 [1,5,7,8,0,3,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(156,p 0x64c5a8caa990730f18a40c51862883142),(625,p 0xc98b51955320e61e3148),(157,p 0xc98b51955120e61e3148),(312,p 0xc98b51555120e61a3148),(625,p 0xc98b5154d120e61a3148),(156,p 0xc98b5154d11ce61a3148)] ?_
  decide +kernel

theorem step78620 : Forces 13 101 10 [1,5,7,0,8,3,0,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step78621 : Forces 13 101 10 [1,5,7,9,8,3,0,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c8),(1,p 0x3262d46534c839839ca),(1,p 0x19316a269a239cc)] ?_
  decide +kernel

theorem step78622 : Forces 13 101 10 [1,5,7,0,8,3,9,0,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step138946 : Forces 13 101 11 [1,5,7,0,8,3,0,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step138947 : Forces 13 101 11 [1,5,7,10,8,3,0,9,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step138948 : Forces 13 101 11 [1,5,7,0,8,3,10,9,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step138949 : Forces 13 101 11 [1,5,7,0,8,3,0,9,10,4,0,2] [] Required := by
  refine priced 80 [(6,p 0x19316a18b48c5a0a94730939468c41862083102),(7,p 0x3262d43c73982108),(1,p 0x64c5a82108)] ?_
  decide +kernel

theorem step138950 : Forces 13 101 11 [1,5,7,0,8,3,0,9,0,4,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step78623 : Forces 13 101 10 [1,5,7,0,8,3,0,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step138946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138947⟩, True.intro⟩, True.intro⟩, step138948⟩, True.intro⟩, step138949⟩, True.intro⟩, step138950⟩, True.intro⟩
  decide +kernel

theorem step78624 : Forces 13 101 10 [1,5,7,0,8,3,0,0,9,4,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step78625 : Forces 13 101 10 [1,5,7,0,8,3,0,0,0,4,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step37337 : Forces 13 101 9 [1,5,7,0,8,3,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step78620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78621⟩, True.intro⟩, True.intro⟩, step78622⟩, step78623⟩, step78624⟩, True.intro⟩, step78625⟩, True.intro⟩
  decide +kernel

theorem step78626 : Forces 13 101 10 [1,5,7,0,0,3,8,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step78627 : Forces 13 101 10 [1,5,7,9,0,3,8,0,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8ca64a0e21061e3148),(1,p 0x64c5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step78628 : Forces 13 101 10 [1,5,7,0,9,3,8,0,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step78629 : Forces 13 101 10 [1,5,7,0,0,3,8,9,0,4,0,2] [] Required := by
  refine priced 10001 [(183,p 0x3262d464c4a0524e29262689041872083902),(549,p 0x19316a2a525025271e68841842082102),(61,p 0x19316a2a525025271e48841842082102),(548,p 0xc98b51525281e48841842082102),(976,p 0xc98b51525281a2108)] ?_
  decide +kernel

theorem step78630 : Forces 13 101 10 [1,5,7,0,0,3,8,0,9,4,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step78631 : Forces 13 101 10 [1,5,7,0,0,3,8,0,0,4,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step37338 : Forces 13 101 9 [1,5,7,0,0,3,8,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step78626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78627⟩, step78628⟩, True.intro⟩, True.intro⟩, step78629⟩, step78630⟩, True.intro⟩, step78631⟩, True.intro⟩
  decide +kernel

theorem step78632 : Forces 13 101 10 [1,5,7,0,0,3,0,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step78633 : Forces 13 101 10 [1,5,7,9,0,3,0,8,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step78634 : Forces 13 101 10 [1,5,7,0,9,3,0,8,0,4,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step78635 : Forces 13 101 10 [1,5,7,0,0,3,9,8,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step78636 : Forces 13 101 10 [1,5,7,0,0,3,0,8,9,4,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step78637 : Forces 13 101 10 [1,5,7,0,0,3,0,8,0,4,9,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step37339 : Forces 13 101 9 [1,5,7,0,0,3,0,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step78632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78633⟩, step78634⟩, True.intro⟩, step78635⟩, True.intro⟩, step78636⟩, True.intro⟩, step78637⟩, True.intro⟩
  decide +kernel

theorem step37340 : Forces 13 101 9 [1,5,7,0,0,3,0,0,8,4,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step37341 : Forces 13 101 9 [1,5,7,0,0,3,0,0,0,4,8,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step16744 : Forces 13 101 8 [1,5,7,0,0,3,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step37335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37336⟩, step37337⟩, True.intro⟩, step37338⟩, step37339⟩, step37340⟩, True.intro⟩, step37341⟩, True.intro⟩
  decide +kernel

theorem step37342 : Forces 13 101 9 [1,5,0,7,0,3,0,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step37343 : Forces 13 101 9 [1,5,8,7,0,3,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(156,p 0x64c5a8caa990730f18a40c51862883142),(625,p 0xc98b51955320e61e3148),(157,p 0xc98b51955120e61e3148),(312,p 0xc98b51555120e61a3148),(625,p 0xc98b5154d120e61a3148),(156,p 0xc98b5154d11ce61a3148)] ?_
  decide +kernel

theorem step37344 : Forces 13 101 9 [1,5,0,7,8,3,0,0,0,4,0,2] [] Required := by
  refine priced 10005 [(202,p 0x64c5a8cb2a94730939441c834618830c2),(556,p 0x64c5a8cb2992730839441c834618830c2),(909,p 0x3262d45513c739818c6),(151,p 0xc5ac4210)] ?_
  decide +kernel

theorem step78638 : Forces 13 101 10 [1,5,0,7,0,3,8,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step78639 : Forces 13 101 10 [1,5,9,7,0,3,8,0,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8ca64a0e21061e3148),(1,p 0x64c5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step78640 : Forces 13 101 10 [1,5,0,7,9,3,8,0,0,4,0,2] [] Required := by
  refine priced 10006 [(227,p 0x3262d4659290714830941442083c718838c2),(228,p 0x3262d4659290714830941442083c618830c2),(909,p 0xc98b5154c841c420c24318818c2),(1363,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step138951 : Forces 13 101 11 [1,5,0,7,0,3,8,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step138952 : Forces 13 101 11 [1,5,10,7,0,3,8,9,0,4,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step138953 : Forces 13 101 11 [1,5,0,7,10,3,8,9,0,4,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step138954 : Forces 13 101 11 [1,5,0,7,0,3,8,9,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step380909 : Forces 13 101 14 [1,5,0,7,0,3,8,9,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step380910 : Forces 13 101 14 [1,5,13,7,0,3,8,9,0,4,10,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step380911 : Forces 13 101 14 [1,5,0,7,13,3,8,9,0,4,10,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step380912 : Forces 13 101 14 [1,5,0,7,0,3,8,9,13,4,10,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step308891 : Forces 13 101 13 [1,5,0,7,0,3,8,9,0,4,10,2] [] Required := by
  refine splitGap ?_ step380909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380910⟩, True.intro⟩, step380911⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216063 : Forces 13 101 12 [1,5,0,7,0,3,8,9,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step308891
  decide +kernel

theorem step138955 : Forces 13 101 11 [1,5,0,7,0,3,8,9,0,4,10,2] [] Required := by
  refine advance 5 7 ?_ step216063
  decide +kernel

theorem step78641 : Forces 13 101 10 [1,5,0,7,0,3,8,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step138951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138952⟩, True.intro⟩, step138953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138954⟩, True.intro⟩, step138955⟩, True.intro⟩
  decide +kernel

theorem step78642 : Forces 13 101 10 [1,5,0,7,0,3,8,0,9,4,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a4a0e25061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step78643 : Forces 13 101 10 [1,5,0,7,0,3,8,0,0,4,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step37345 : Forces 13 101 9 [1,5,0,7,0,3,8,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step78638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78639⟩, True.intro⟩, step78640⟩, True.intro⟩, True.intro⟩, step78641⟩, step78642⟩, True.intro⟩, step78643⟩, True.intro⟩
  decide +kernel

theorem step78644 : Forces 13 101 10 [1,5,0,7,0,3,0,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78645 : Forces 13 101 10 [1,5,9,7,0,3,0,8,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step78646 : Forces 13 101 10 [1,5,0,7,9,3,0,8,0,4,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step138956 : Forces 13 101 11 [1,5,0,7,0,3,9,8,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step138957 : Forces 13 101 11 [1,5,10,7,0,3,9,8,0,4,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step138958 : Forces 13 101 11 [1,5,0,7,10,3,9,8,0,4,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step138959 : Forces 13 101 11 [1,5,0,7,0,3,9,8,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step138960 : Forces 13 101 11 [1,5,0,7,0,3,9,8,0,4,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step78647 : Forces 13 101 10 [1,5,0,7,0,3,9,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step138956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138957⟩, True.intro⟩, step138958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138959⟩, True.intro⟩, step138960⟩, True.intro⟩
  decide +kernel

theorem step78648 : Forces 13 101 10 [1,5,0,7,0,3,0,8,9,4,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step138961 : Forces 13 101 11 [1,5,0,7,0,3,0,8,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138962 : Forces 13 101 11 [1,5,10,7,0,3,0,8,0,4,9,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step138963 : Forces 13 101 11 [1,5,0,7,10,3,0,8,0,4,9,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step138964 : Forces 13 101 11 [1,5,0,7,0,3,10,8,0,4,9,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step138965 : Forces 13 101 11 [1,5,0,7,0,3,0,8,10,4,9,2] [] Required := by
  refine priced 10000 [(769,p 0x1320e61e394824418820c2),(385,p 0x1120e61e394824418820c2),(384,p 0x111ce61a314824418820c2),(385,p 0x2239cc34629020c6)] ?_
  decide +kernel

theorem step78649 : Forces 13 101 10 [1,5,0,7,0,3,0,8,0,4,9,2] [] Required := by
  refine splitGap ?_ step138961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138962⟩, True.intro⟩, step138963⟩, True.intro⟩, step138964⟩, True.intro⟩, step138965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37346 : Forces 13 101 9 [1,5,0,7,0,3,0,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step78644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78645⟩, True.intro⟩, step78646⟩, True.intro⟩, step78647⟩, True.intro⟩, step78648⟩, True.intro⟩, step78649⟩, True.intro⟩
  decide +kernel

theorem step37347 : Forces 13 101 9 [1,5,0,7,0,3,0,0,8,4,0,2] [] Required := by
  refine priced 10000 [(70,p 0x64c5a862d265930e62a51483c718838c2),(194,p 0x64c5a862d265528e622394834518828c2),(53,p 0x64c5a862d255524e61e394824418820c2),(915,p 0x64c5a862d255120e61e314824418820c2),(300,p 0x64c5a862d25511ce61e314824318818c2)] ?_
  decide +kernel

theorem step78650 : Forces 13 101 10 [1,5,0,7,0,3,0,0,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78651 : Forces 13 101 10 [1,5,9,7,0,3,0,0,0,4,8,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step78652 : Forces 13 101 10 [1,5,0,7,9,3,0,0,0,4,8,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step78653 : Forces 13 101 10 [1,5,0,7,0,3,9,0,0,4,8,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step216064 : Forces 13 101 12 [1,5,0,7,0,3,0,9,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step216065 : Forces 13 101 12 [1,5,11,7,0,3,0,9,0,4,8,2] [] Required := by
  refine priced 10000 [(238,p 0x1931282649cc3462903146),(238,p 0xc98941120e61a3148),(1905,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step216066 : Forces 13 101 12 [1,5,0,7,11,3,0,9,0,4,8,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step216067 : Forces 13 101 12 [1,5,0,7,0,3,11,9,0,4,8,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step216068 : Forces 13 101 12 [1,5,0,7,0,3,0,9,11,4,8,2] [] Required := by
  refine priced 4 [(1,p 0x1120e61a314824318818c2)] ?_
  decide +kernel

theorem step138966 : Forces 13 101 11 [1,5,0,7,0,3,0,9,0,4,8,2] [] Required := by
  refine splitGap ?_ step216064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216065⟩, True.intro⟩, step216066⟩, True.intro⟩, step216067⟩, True.intro⟩, step216068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78654 : Forces 13 101 10 [1,5,0,7,0,3,0,9,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step138966
  decide +kernel

theorem step78655 : Forces 13 101 10 [1,5,0,7,0,3,0,0,9,4,8,2] [] Required := by
  refine priced 20 [(1,p 0x55320e61e314824418820c2),(1,p 0x55120e61e314824418820c2),(1,p 0x55120e61e314824318818c2),(1,p 0x5511ce61e314824318818c2)] ?_
  decide +kernel

theorem step37348 : Forces 13 101 9 [1,5,0,7,0,3,0,0,0,4,8,2] [] Required := by
  refine splitGap ?_ step78650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78651⟩, True.intro⟩, step78652⟩, True.intro⟩, step78653⟩, step78654⟩, step78655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16745 : Forces 13 101 8 [1,5,0,7,0,3,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step37342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37343⟩, True.intro⟩, step37344⟩, True.intro⟩, step37345⟩, step37346⟩, step37347⟩, True.intro⟩, step37348⟩, True.intro⟩
  decide +kernel

theorem step37349 : Forces 13 101 9 [1,5,0,0,7,3,0,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step78656 : Forces 13 101 10 [1,5,8,0,7,3,0,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step78657 : Forces 13 101 10 [1,5,8,9,7,3,0,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c8),(1,p 0x3262d46534c839839ca),(1,p 0x19316a269a239cc)] ?_
  decide +kernel

theorem step78658 : Forces 13 101 10 [1,5,8,0,7,3,9,0,0,4,0,2] [] Required := by
  refine priced 10005 [(556,p 0x3262d4655290712830841478e41862083102),(185,p 0x64c5a8aa6420e21061a2106),(1296,p 0xc98b5154c841c2108),(185,p 0xc98b51544841c2108)] ?_
  decide +kernel

theorem step216069 : Forces 13 101 12 [1,5,8,0,7,3,0,9,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step216070 : Forces 13 101 12 [1,5,8,11,7,3,0,9,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step216071 : Forces 13 101 12 [1,5,8,0,7,3,11,9,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step216072 : Forces 13 101 12 [1,5,8,0,7,3,0,9,11,4,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0x3262d43c73982108),(714,p 0x62d6)] ?_
  decide +kernel

theorem step216073 : Forces 13 101 12 [1,5,8,0,7,3,0,9,0,4,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step138967 : Forces 13 101 11 [1,5,8,0,7,3,0,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step216069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216070⟩, True.intro⟩, True.intro⟩, step216071⟩, True.intro⟩, step216072⟩, True.intro⟩, step216073⟩, True.intro⟩
  decide +kernel

theorem step78659 : Forces 13 101 10 [1,5,8,0,7,3,0,9,0,4,0,2] [] Required := by
  refine advance 4 6 ?_ step138967
  decide +kernel

theorem step78660 : Forces 13 101 10 [1,5,8,0,7,3,0,0,9,4,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step78661 : Forces 13 101 10 [1,5,8,0,7,3,0,0,0,4,9,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step37350 : Forces 13 101 9 [1,5,8,0,7,3,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step78656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78657⟩, True.intro⟩, True.intro⟩, step78658⟩, step78659⟩, step78660⟩, True.intro⟩, step78661⟩, True.intro⟩
  decide +kernel

theorem step37351 : Forces 13 101 9 [1,5,0,8,7,3,0,0,0,4,0,2] [] Required := by
  refine priced 10005 [(202,p 0x64c5a8cb2a94730939441c834618830c2),(556,p 0x64c5a8cb2992730839441c834618830c2),(909,p 0x3262d45513c739818c6),(151,p 0xc5ac4210)] ?_
  decide +kernel

theorem step37352 : Forces 13 101 9 [1,5,0,0,7,3,8,0,0,4,0,2] [] Required := by
  refine priced 100 [(3,p 0x64c5a8cb2620e29061482913c718838c2),(1,p 0x64c5a8cb2620e29061482913c618830c2),(4,p 0x19316a2e990838d1c318818c2),(2,p 0x19316a2a890838d1c318818c2),(8,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step78662 : Forces 13 101 10 [1,5,0,0,7,3,0,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step216074 : Forces 13 101 12 [1,5,9,0,7,3,0,8,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step216075 : Forces 13 101 12 [1,5,9,11,7,3,0,8,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step216076 : Forces 13 101 12 [1,5,9,0,7,3,11,8,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step216077 : Forces 13 101 12 [1,5,9,0,7,3,0,8,11,4,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step216078 : Forces 13 101 12 [1,5,9,0,7,3,0,8,0,4,11,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step138968 : Forces 13 101 11 [1,5,9,0,7,3,0,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step216074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216075⟩, True.intro⟩, True.intro⟩, step216076⟩, True.intro⟩, step216077⟩, True.intro⟩, step216078⟩, True.intro⟩
  decide +kernel

theorem step78663 : Forces 13 101 10 [1,5,9,0,7,3,0,8,0,4,0,2] [] Required := by
  refine advance 4 6 ?_ step138968
  decide +kernel

theorem step78664 : Forces 13 101 10 [1,5,0,9,7,3,0,8,0,4,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step78665 : Forces 13 101 10 [1,5,0,0,7,3,9,8,0,4,0,2] [] Required := by
  refine priced 200 [(2,p 0x3262d464c4a0624e312618929544818840c2),(3,p 0x3262d464c4a0624e312614929544818840c2),(2,p 0x3262d464c4a0624e31261492953c618830c2),(28,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step78666 : Forces 13 101 10 [1,5,0,0,7,3,0,8,9,4,0,2] [] Required := by
  refine priced 10005 [(541,p 0x3262d4316918b41528e612728f34618830c2),(270,p 0x3262d4316916b41120e60e728d24318818c2),(270,p 0xc98b50c5a488e730d1c318818c2),(270,p 0x64c5a888e730b1c318818c2),(271,p 0x64c5a878e730b1c318818c2)] ?_
  decide +kernel

theorem step308892 : Forces 13 101 13 [1,5,0,0,7,3,0,8,0,4,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step420415 : Forces 13 101 15 [1,5,12,0,7,3,0,8,0,4,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step447200 : Forces 13 101 17 [1,5,12,14,7,3,0,8,0,4,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447201 : Forces 13 101 17 [1,5,12,14,7,3,16,8,0,4,9,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step447202 : Forces 13 101 17 [1,5,12,14,7,3,0,8,16,4,9,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step439429 : Forces 13 101 16 [1,5,12,14,7,3,0,8,0,4,9,2] [] Required := by
  refine splitGap ?_ step447200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447201⟩, True.intro⟩, step447202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420416 : Forces 13 101 15 [1,5,12,14,7,3,0,8,0,4,9,2] [] Required := by
  refine advance 9 12 ?_ step439429
  decide +kernel

theorem step420417 : Forces 13 101 15 [1,5,12,0,7,3,14,8,0,4,9,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step420418 : Forces 13 101 15 [1,5,12,0,7,3,0,8,14,4,9,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step380913 : Forces 13 101 14 [1,5,12,0,7,3,0,8,0,4,9,2] [] Required := by
  refine splitGap ?_ step420415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420416⟩, True.intro⟩, True.intro⟩, step420417⟩, True.intro⟩, step420418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308893 : Forces 13 101 13 [1,5,12,0,7,3,0,8,0,4,9,2] [] Required := by
  refine advance 9 11 ?_ step380913
  decide +kernel

theorem step420419 : Forces 13 101 15 [1,5,0,12,7,3,0,8,0,4,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step420420 : Forces 13 101 15 [1,5,14,12,7,3,0,8,0,4,9,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step420421 : Forces 13 101 15 [1,5,0,12,7,3,14,8,0,4,9,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step420422 : Forces 13 101 15 [1,5,0,12,7,3,0,8,14,4,9,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step380914 : Forces 13 101 14 [1,5,0,12,7,3,0,8,0,4,9,2] [] Required := by
  refine splitGap ?_ step420419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420421⟩, True.intro⟩, step420422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308894 : Forces 13 101 13 [1,5,0,12,7,3,0,8,0,4,9,2] [] Required := by
  refine advance 9 11 ?_ step380914
  decide +kernel

theorem step308895 : Forces 13 101 13 [1,5,0,0,7,3,12,8,0,4,9,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step308896 : Forces 13 101 13 [1,5,0,0,7,3,0,8,12,4,9,2] [] Required := by
  refine priced 4 [(1,p 0x111ce60e728d24318818c2)] ?_
  decide +kernel

theorem step216079 : Forces 13 101 12 [1,5,0,0,7,3,0,8,0,4,9,2] [] Required := by
  refine splitGap ?_ step308892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308893⟩, step308894⟩, True.intro⟩, True.intro⟩, step308895⟩, True.intro⟩, step308896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138969 : Forces 13 101 11 [1,5,0,0,7,3,0,8,0,4,9,2] [] Required := by
  refine advance 10 12 ?_ step216079
  decide +kernel

theorem step78667 : Forces 13 101 10 [1,5,0,0,7,3,0,8,0,4,9,2] [] Required := by
  refine advance 4 6 ?_ step138969
  decide +kernel

theorem step37353 : Forces 13 101 9 [1,5,0,0,7,3,0,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step78662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78663⟩, step78664⟩, True.intro⟩, True.intro⟩, step78665⟩, True.intro⟩, step78666⟩, True.intro⟩, step78667⟩, True.intro⟩
  decide +kernel

theorem step37354 : Forces 13 101 9 [1,5,0,0,7,3,0,0,8,4,0,2] [] Required := by
  refine priced 10002 [(588,p 0x64c5a862d265528e612728f34618830c2),(294,p 0x64c5a862d25511ce60e728d24318818c2),(589,p 0x64c5a862d24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step37355 : Forces 13 101 9 [1,5,0,0,7,3,0,0,0,4,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step16746 : Forces 13 101 8 [1,5,0,0,7,3,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step37349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37350⟩, step37351⟩, True.intro⟩, True.intro⟩, step37352⟩, step37353⟩, step37354⟩, True.intro⟩, step37355⟩, True.intro⟩
  decide +kernel

theorem step37356 : Forces 13 101 9 [1,5,0,0,0,3,7,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step78668 : Forces 13 101 10 [1,5,8,0,0,3,7,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step78669 : Forces 13 101 10 [1,5,8,9,0,3,7,0,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8ca64a0e21061e3148),(1,p 0x64c5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step78670 : Forces 13 101 10 [1,5,8,0,9,3,7,0,0,4,0,2] [] Required := by
  refine priced 10005 [(556,p 0x3262d4655290712830841478e41862083102),(185,p 0x64c5a8aa6420e21061a2106),(1296,p 0xc98b5154c841c2108),(185,p 0xc98b51544841c2108)] ?_
  decide +kernel

theorem step78671 : Forces 13 101 10 [1,5,8,0,0,3,7,9,0,4,0,2] [] Required := by
  refine priced 10001 [(183,p 0x3262d464c4a0524e29262689041872083902),(549,p 0x19316a2a525025271e68841842082102),(61,p 0x19316a2a525025271e48841842082102),(548,p 0xc98b51525281e48841842082102),(976,p 0xc98b51525281a2108)] ?_
  decide +kernel

theorem step78672 : Forces 13 101 10 [1,5,8,0,0,3,7,0,9,4,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step78673 : Forces 13 101 10 [1,5,8,0,0,3,7,0,0,4,9,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step37357 : Forces 13 101 9 [1,5,8,0,0,3,7,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step78668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78669⟩, step78670⟩, True.intro⟩, True.intro⟩, step78671⟩, step78672⟩, True.intro⟩, step78673⟩, True.intro⟩
  decide +kernel

theorem step78674 : Forces 13 101 10 [1,5,0,8,0,3,7,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step78675 : Forces 13 101 10 [1,5,9,8,0,3,7,0,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8ca64a0e21061e3148),(1,p 0x64c5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step78676 : Forces 13 101 10 [1,5,0,8,9,3,7,0,0,4,0,2] [] Required := by
  refine priced 10006 [(227,p 0x3262d4659290714830941442083c718838c2),(228,p 0x3262d4659290714830941442083c618830c2),(909,p 0xc98b5154c841c420c24318818c2),(1363,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step216080 : Forces 13 101 12 [1,5,0,8,0,3,7,9,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step216081 : Forces 13 101 12 [1,5,11,8,0,3,7,9,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step216082 : Forces 13 101 12 [1,5,0,8,11,3,7,9,0,4,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step216083 : Forces 13 101 12 [1,5,0,8,0,3,7,9,11,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step308897 : Forces 13 101 13 [1,5,0,8,0,3,7,9,0,4,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step308898 : Forces 13 101 13 [1,5,12,8,0,3,7,9,0,4,11,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step308899 : Forces 13 101 13 [1,5,0,8,12,3,7,9,0,4,11,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step308900 : Forces 13 101 13 [1,5,0,8,0,3,7,9,12,4,11,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step216084 : Forces 13 101 12 [1,5,0,8,0,3,7,9,0,4,11,2] [] Required := by
  refine splitGap ?_ step308897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308898⟩, True.intro⟩, step308899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138970 : Forces 13 101 11 [1,5,0,8,0,3,7,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step216080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216081⟩, True.intro⟩, step216082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216083⟩, True.intro⟩, step216084⟩, True.intro⟩
  decide +kernel

theorem step78677 : Forces 13 101 10 [1,5,0,8,0,3,7,9,0,4,0,2] [] Required := by
  refine advance 5 7 ?_ step138970
  decide +kernel

theorem step78678 : Forces 13 101 10 [1,5,0,8,0,3,7,0,9,4,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a4a0e25061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step308901 : Forces 13 101 13 [1,5,0,8,0,3,7,0,0,4,9,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step308902 : Forces 13 101 13 [1,5,12,8,0,3,7,0,0,4,9,2] [] Required := by
  refine priced 11 [(1,p 0xca64a0e21061e3948),(1,p 0xca6420e21061e3148),(2,p 0x4210)] ?_
  decide +kernel

theorem step308903 : Forces 13 101 13 [1,5,0,8,12,3,7,0,0,4,9,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step420423 : Forces 13 101 15 [1,5,0,8,0,3,7,12,0,4,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step420424 : Forces 13 101 15 [1,5,14,8,0,3,7,12,0,4,9,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step420425 : Forces 13 101 15 [1,5,0,8,14,3,7,12,0,4,9,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step447203 : Forces 13 101 17 [1,5,0,8,0,3,7,12,14,4,9,2] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step447204 : Forces 13 101 17 [1,5,16,8,0,3,7,12,14,4,9,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step447205 : Forces 13 101 17 [1,5,0,8,16,3,7,12,14,4,9,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step439430 : Forces 13 101 16 [1,5,0,8,0,3,7,12,14,4,9,2] [] Required := by
  refine splitGap ?_ step447203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447204⟩, True.intro⟩, step447205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420426 : Forces 13 101 15 [1,5,0,8,0,3,7,12,14,4,9,2] [] Required := by
  refine advance 9 12 ?_ step439430
  decide +kernel

theorem step380915 : Forces 13 101 14 [1,5,0,8,0,3,7,12,0,4,9,2] [] Required := by
  refine splitGap ?_ step420423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420424⟩, True.intro⟩, step420425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308904 : Forces 13 101 13 [1,5,0,8,0,3,7,12,0,4,9,2] [] Required := by
  refine advance 9 11 ?_ step380915
  decide +kernel

theorem step308905 : Forces 13 101 13 [1,5,0,8,0,3,7,0,12,4,9,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step216085 : Forces 13 101 12 [1,5,0,8,0,3,7,0,0,4,9,2] [] Required := by
  refine splitGap ?_ step308901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308902⟩, True.intro⟩, step308903⟩, True.intro⟩, True.intro⟩, step308904⟩, step308905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138971 : Forces 13 101 11 [1,5,0,8,0,3,7,0,0,4,9,2] [] Required := by
  refine advance 10 12 ?_ step216085
  decide +kernel

theorem step78679 : Forces 13 101 10 [1,5,0,8,0,3,7,0,0,4,9,2] [] Required := by
  refine advance 5 7 ?_ step138971
  decide +kernel

theorem step37358 : Forces 13 101 9 [1,5,0,8,0,3,7,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step78674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78675⟩, True.intro⟩, step78676⟩, True.intro⟩, True.intro⟩, step78677⟩, step78678⟩, True.intro⟩, step78679⟩, True.intro⟩
  decide +kernel

theorem step37359 : Forces 13 101 9 [1,5,0,0,8,3,7,0,0,4,0,2] [] Required := by
  refine priced 100 [(3,p 0x64c5a8cb2620e29061482913c718838c2),(1,p 0x64c5a8cb2620e29061482913c618830c2),(4,p 0x19316a2e990838d1c318818c2),(2,p 0x19316a2a890838d1c318818c2),(8,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step78680 : Forces 13 101 10 [1,5,0,0,0,3,7,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step78681 : Forces 13 101 10 [1,5,9,0,0,3,7,8,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step216086 : Forces 13 101 12 [1,5,0,9,0,3,7,8,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step216087 : Forces 13 101 12 [1,5,11,9,0,3,7,8,0,4,0,2] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e3148),(833,p 0x3262d454a4a0314a)] ?_
  decide +kernel

theorem step216088 : Forces 13 101 12 [1,5,0,9,11,3,7,8,0,4,0,2] [] Required := by
  refine priced 10001 [(123,p 0x19316a326250312718930a494524844718838c2),(164,p 0xc98b519312814938a4984a4a44718838c2),(1803,p 0x19316a2a4a501c318818c2)] ?_
  decide +kernel

theorem step216089 : Forces 13 101 12 [1,5,0,9,0,3,7,8,11,4,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step216090 : Forces 13 101 12 [1,5,0,9,0,3,7,8,0,4,11,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step138972 : Forces 13 101 11 [1,5,0,9,0,3,7,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step216086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216087⟩, True.intro⟩, step216088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216089⟩, True.intro⟩, step216090⟩, True.intro⟩
  decide +kernel

theorem step78682 : Forces 13 101 10 [1,5,0,9,0,3,7,8,0,4,0,2] [] Required := by
  refine advance 5 7 ?_ step138972
  decide +kernel

theorem step78683 : Forces 13 101 10 [1,5,0,0,9,3,7,8,0,4,0,2] [] Required := by
  refine priced 200 [(2,p 0x3262d464c4a0624e312618929544818840c2),(3,p 0x3262d464c4a0624e312614929544818840c2),(2,p 0x3262d464c4a0624e31261492953c618830c2),(28,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step78684 : Forces 13 101 10 [1,5,0,0,0,3,7,8,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step78685 : Forces 13 101 10 [1,5,0,0,0,3,7,8,0,4,9,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step37360 : Forces 13 101 9 [1,5,0,0,0,3,7,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step78680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78681⟩, step78682⟩, step78683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78684⟩, True.intro⟩, step78685⟩, True.intro⟩
  decide +kernel

theorem step78686 : Forces 13 101 10 [1,5,0,0,0,3,7,0,8,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step78687 : Forces 13 101 10 [1,5,9,0,0,3,7,0,8,4,0,2] [] Required := by
  refine priced 10003 [(143,p 0x3262d431692a520e29062278e41862083102),(571,p 0x3262d431692a4a0e25061e68841842082102),(572,p 0x3262d431692a4a0e21061e68841842082102),(1143,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step78688 : Forces 13 101 10 [1,5,0,9,0,3,7,0,8,4,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a4a0e25061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step78689 : Forces 13 101 10 [1,5,0,0,9,3,7,0,8,4,0,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step78690 : Forces 13 101 10 [1,5,0,0,0,3,7,9,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step78691 : Forces 13 101 10 [1,5,0,0,0,3,7,0,8,4,9,2] [] Required := by
  refine priced 10002 [(1429,p 0x54941c420c3cd24418820c2),(1428,p 0x842069218c6)] ?_
  decide +kernel

theorem step37361 : Forces 13 101 9 [1,5,0,0,0,3,7,0,8,4,0,2] [] Required := by
  refine splitGap ?_ step78686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78687⟩, step78688⟩, step78689⟩, True.intro⟩, True.intro⟩, step78690⟩, True.intro⟩, True.intro⟩, step78691⟩, True.intro⟩
  decide +kernel

theorem step37362 : Forces 13 101 9 [1,5,0,0,0,3,7,0,0,4,8,2] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step16747 : Forces 13 101 8 [1,5,0,0,0,3,7,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step37356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37357⟩, step37358⟩, step37359⟩, True.intro⟩, True.intro⟩, step37360⟩, step37361⟩, True.intro⟩, step37362⟩, True.intro⟩
  decide +kernel

end Pure13L101
