import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8520 : Forces 13 101 7 [1,0,4,0,0,0,0,5,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f1483162882),(1,p 0x19316a324a504d13cd1083122082),(1,p 0x64c5a899294113cd14840e1882)] ?_
  decide +kernel

theorem step41033 : Forces 13 101 9 [1,6,4,0,0,0,0,5,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a278a41852082902),(1,p 0xc98b51925282689e68841842082102),(1,p 0xc98b51325282279a2908)] ?_
  decide +kernel

theorem step41034 : Forces 13 101 9 [1,6,4,8,0,0,0,5,0,3,0,2] [] Required := by
  refine priced 10001 [(769,p 0x64c5a8b94941344d18a40a51852882942),(257,p 0xc98b51529282689a2948),(769,p 0xc98b51529282289a2948),(513,p 0xc98b51325282279a2948),(256,p 0x1e318c)] ?_
  decide +kernel

theorem step85163 : Forces 13 101 10 [1,6,4,0,8,0,0,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step85164 : Forces 13 101 10 [1,6,4,9,8,0,0,5,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step318246 : Forces 13 101 13 [1,6,4,0,8,9,0,5,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step318247 : Forces 13 101 13 [1,6,4,12,8,9,0,5,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step318248 : Forces 13 101 13 [1,6,4,0,8,9,12,5,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step318249 : Forces 13 101 13 [1,6,4,0,8,9,0,5,12,3,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step318250 : Forces 13 101 13 [1,6,4,0,8,9,0,5,0,3,12,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step224985 : Forces 13 101 12 [1,6,4,0,8,9,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step318246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318247⟩, True.intro⟩, True.intro⟩, step318248⟩, True.intro⟩, step318249⟩, True.intro⟩, step318250⟩, True.intro⟩
  decide +kernel

theorem step146450 : Forces 13 101 11 [1,6,4,0,8,9,0,5,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224985
  decide +kernel

theorem step85165 : Forces 13 101 10 [1,6,4,0,8,9,0,5,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step146450
  decide +kernel

theorem step318251 : Forces 13 101 13 [1,6,4,0,8,0,9,5,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step318252 : Forces 13 101 13 [1,6,4,12,8,0,9,5,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x19316a3262502d272a498a20c41061863083182),(104,p 0x19316a3262502d272a498a1cc40e61863083182),(48,p 0x19316a3262502d272a418a1cc40e61863083182),(19,p 0x64c5a8c98940b49c89062873103986),(200,p 0x64c5a8c98940b49c89062863103186),(200,p 0x64c5a8c98940a49c89062863103186),(19,p 0x64c5a8c96940a49c89062863103186),(19,p 0x19316a325a504473143188),(57,p 0xc98b5192d2822398a),(38,p 0xc98b519292822398a),(19,p 0xc98b515292822318a),(915,p 0x3262d429291e318a)] ?_
  decide +kernel

theorem step387308 : Forces 13 101 14 [1,6,4,0,8,12,9,5,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step387309 : Forces 13 101 14 [1,6,4,13,8,12,9,5,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step387310 : Forces 13 101 14 [1,6,4,0,8,12,9,5,13,3,0,2] [] Required := by
  refine collision 5 7 7 10 21 ?_
  decide +kernel

theorem step387311 : Forces 13 101 14 [1,6,4,0,8,12,9,5,0,3,13,2] [] Required := by
  refine priced 10 [(1,p 0x54a4a058a41842082102),(2,p 0x152528122106)] ?_
  decide +kernel

theorem step318253 : Forces 13 101 13 [1,6,4,0,8,12,9,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step387308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387310⟩, True.intro⟩, step387311⟩, True.intro⟩
  decide +kernel

theorem step318254 : Forces 13 101 13 [1,6,4,0,8,0,9,5,12,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step318255 : Forces 13 101 13 [1,6,4,0,8,0,9,5,0,3,12,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step224986 : Forces 13 101 12 [1,6,4,0,8,0,9,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step318251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318252⟩, True.intro⟩, step318253⟩, True.intro⟩, True.intro⟩, step318254⟩, True.intro⟩, step318255⟩, True.intro⟩
  decide +kernel

theorem step146451 : Forces 13 101 11 [1,6,4,0,8,0,9,5,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224986
  decide +kernel

theorem step85166 : Forces 13 101 10 [1,6,4,0,8,0,9,5,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step146451
  decide +kernel

theorem step85167 : Forces 13 101 10 [1,6,4,0,8,0,0,5,9,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41754931489041862083102),(104,p 0x3262d4316918b41754931478e41862083102),(48,p 0x3262d4316918b41754831478e41862083102),(19,p 0x3262d4316918b41744831478e41852082902),(200,p 0x3262d4316918b41744831468c41852082902),(200,p 0x3262d4316918b41544831468c41852082902),(19,p 0x3262d4316916b41544831468c41852082902),(19,p 0x3262d4316916b41144731468a41852082902),(57,p 0x3262d4316916b41144731458a41842082102),(38,p 0x19316a18b49144731458a41842082102),(19,p 0xc98b51144631458a41842082102),(915,p 0x3262d444f18c5122106)] ?_
  decide +kernel

theorem step85168 : Forces 13 101 10 [1,6,4,0,8,0,0,5,0,3,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step41035 : Forces 13 101 9 [1,6,4,0,8,0,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85164⟩, True.intro⟩, step85165⟩, step85166⟩, True.intro⟩, step85167⟩, True.intro⟩, step85168⟩, True.intro⟩
  decide +kernel

theorem step85169 : Forces 13 101 10 [1,6,4,0,0,8,0,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step85170 : Forces 13 101 10 [1,6,4,9,0,8,0,5,0,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d454a4a0990730f18a40c51852882942),(750,p 0x64c5a8a94941320e61a2948),(416,p 0x64c5a8a94941120e61a2948),(334,p 0x64c5a8a9494111ce61a2948),(250,p 0x64c5a899294111ce61a2948),(333,p 0x19316a264a501ce71a2948)] ?_
  decide +kernel

theorem step318256 : Forces 13 101 13 [1,6,4,0,9,8,0,5,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step318257 : Forces 13 101 13 [1,6,4,12,9,8,0,5,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step318258 : Forces 13 101 13 [1,6,4,0,9,8,12,5,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step318259 : Forces 13 101 13 [1,6,4,0,9,8,0,5,12,3,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step318260 : Forces 13 101 13 [1,6,4,0,9,8,0,5,0,3,12,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step224987 : Forces 13 101 12 [1,6,4,0,9,8,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step318256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318257⟩, True.intro⟩, True.intro⟩, step318258⟩, True.intro⟩, step318259⟩, True.intro⟩, step318260⟩, True.intro⟩
  decide +kernel

theorem step146452 : Forces 13 101 11 [1,6,4,0,9,8,0,5,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224987
  decide +kernel

theorem step85171 : Forces 13 101 10 [1,6,4,0,9,8,0,5,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step146452
  decide +kernel

theorem step85172 : Forces 13 101 10 [1,6,4,0,0,8,9,5,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281e58841842082102),(1,p 0x3262d454a4a07962106)] ?_
  decide +kernel

theorem step85173 : Forces 13 101 10 [1,6,4,0,0,8,0,5,9,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e62689041862083102),(104,p 0x3262d4316918b41728e62678e41862083102),(48,p 0x3262d4316918b41728e62278e41862083102),(19,p 0x3262d4316918b41720e62278e41852082902),(200,p 0x3262d4316918b41720e62268c41852082902),(200,p 0x3262d4316918b41520e62268c41852082902),(19,p 0x3262d4316916b41520e62268c41852082902),(19,p 0x3262d4316916b41120e61e68a41852082902),(57,p 0x3262d4316916b41120e61e58a41842082102),(38,p 0x19316a18b49120e61e58a41842082102),(19,p 0xc98b51120e61a58a41842082102),(915,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step85174 : Forces 13 101 10 [1,6,4,0,0,8,0,5,0,3,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step41036 : Forces 13 101 9 [1,6,4,0,0,8,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85170⟩, step85171⟩, True.intro⟩, step85172⟩, True.intro⟩, step85173⟩, True.intro⟩, step85174⟩, True.intro⟩
  decide +kernel

theorem step41037 : Forces 13 101 9 [1,6,4,0,0,0,8,5,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a8a94940949c89e58a41842082102),(1,p 0xc98b51525281e6922106)] ?_
  decide +kernel

theorem step41038 : Forces 13 101 9 [1,6,4,0,0,0,0,5,8,3,0,2] [] Required := by
  refine collision 0 3 8 10 11 ?_
  decide +kernel

theorem step41039 : Forces 13 101 9 [1,6,4,0,0,0,0,5,0,3,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step18483 : Forces 13 101 8 [1,6,4,0,0,0,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step41033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41034⟩, step41035⟩, step41036⟩, step41037⟩, True.intro⟩, step41038⟩, True.intro⟩, step41039⟩, True.intro⟩
  decide +kernel

theorem step8521 : Forces 13 101 7 [1,6,4,0,0,0,0,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18483
  decide +kernel

theorem step8522 : Forces 13 101 7 [1,0,4,6,0,0,0,5,0,3,0,2] [] Required := by
  refine priced 10003 [(413,p 0xc98b51931282eaa2394818a3162882),(46,p 0xc98b5193128268a2314818a3162882),(963,p 0xc98b51529282289a314814a3122082),(92,p 0x64c5a8a94941144b14a4122082)] ?_
  decide +kernel

theorem step18484 : Forces 13 101 8 [1,0,4,0,6,0,0,5,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f1483162882),(1,p 0xc98b51925282688e628d1083122082),(1,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step85175 : Forces 13 101 10 [1,7,4,0,6,0,0,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step85176 : Forces 13 101 10 [1,7,4,9,6,0,0,5,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step146453 : Forces 13 101 11 [1,7,4,0,6,9,0,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146454 : Forces 13 101 11 [1,7,4,10,6,9,0,5,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step146455 : Forces 13 101 11 [1,7,4,0,6,9,10,5,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step146456 : Forces 13 101 11 [1,7,4,0,6,9,0,5,10,3,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step146457 : Forces 13 101 11 [1,7,4,0,6,9,0,5,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step85177 : Forces 13 101 10 [1,7,4,0,6,9,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step146453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146454⟩, True.intro⟩, True.intro⟩, step146455⟩, True.intro⟩, step146456⟩, True.intro⟩, step146457⟩, True.intro⟩
  decide +kernel

theorem step146458 : Forces 13 101 11 [1,7,4,0,6,0,9,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146459 : Forces 13 101 11 [1,7,4,10,6,0,9,5,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step146460 : Forces 13 101 11 [1,7,4,0,6,10,9,5,0,3,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94940949c68a41842082102),(6,p 0xc98b5152928162106),(1,p 0xc98b5094a42108)] ?_
  decide +kernel

theorem step146461 : Forces 13 101 11 [1,7,4,0,6,0,9,5,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step146462 : Forces 13 101 11 [1,7,4,0,6,0,9,5,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step85178 : Forces 13 101 10 [1,7,4,0,6,0,9,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step146458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146459⟩, True.intro⟩, step146460⟩, True.intro⟩, True.intro⟩, step146461⟩, True.intro⟩, step146462⟩, True.intro⟩
  decide +kernel

theorem step85179 : Forces 13 101 10 [1,7,4,0,6,0,0,5,9,3,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step85180 : Forces 13 101 10 [1,7,4,0,6,0,0,5,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step41040 : Forces 13 101 9 [1,7,4,0,6,0,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85176⟩, True.intro⟩, step85177⟩, step85178⟩, True.intro⟩, step85179⟩, True.intro⟩, step85180⟩, True.intro⟩
  decide +kernel

theorem step18485 : Forces 13 101 8 [1,7,4,0,6,0,0,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41040
  decide +kernel

theorem step18486 : Forces 13 101 8 [1,0,4,7,6,0,0,5,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c989417549314418820c31a3082),(104,p 0x64c5a8c98941754931439881cc31a3082),(48,p 0x64c5a8c98941754831439881cc31a3082),(19,p 0x64c5a8c98941744831439881cc3162882),(200,p 0x64c5a8c989417448314318818c3162882),(200,p 0x64c5a8c989415448314318818c3162882),(19,p 0x64c5a8c969415448314318818c3162882),(19,p 0x3262d464b4a08a2398a18c4162882),(57,p 0x19316a325a504511cc5122082),(38,p 0x19316a3252504511cc5122082),(19,p 0x19316a2a525045118c5122082),(915,p 0x64c5a8525244f18c50e1882)] ?_
  decide +kernel

theorem step41041 : Forces 13 101 9 [1,0,4,0,6,7,0,5,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step41042 : Forces 13 101 9 [1,8,4,0,6,7,0,5,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step41043 : Forces 13 101 9 [1,0,4,8,6,7,0,5,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step41044 : Forces 13 101 9 [1,0,4,0,6,7,8,5,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step41045 : Forces 13 101 9 [1,0,4,0,6,7,0,5,8,3,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step41046 : Forces 13 101 9 [1,0,4,0,6,7,0,5,0,3,8,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step18487 : Forces 13 101 8 [1,0,4,0,6,7,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step41041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41042⟩, True.intro⟩, step41043⟩, True.intro⟩, True.intro⟩, step41044⟩, True.intro⟩, step41045⟩, True.intro⟩, step41046⟩, True.intro⟩
  decide +kernel

theorem step41047 : Forces 13 101 9 [1,0,4,0,6,0,7,5,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step41048 : Forces 13 101 9 [1,8,4,0,6,0,7,5,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step41049 : Forces 13 101 9 [1,0,4,8,6,0,7,5,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step41050 : Forces 13 101 9 [1,0,4,0,6,8,7,5,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41051 : Forces 13 101 9 [1,0,4,0,6,0,7,5,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step85181 : Forces 13 101 10 [1,0,4,0,6,0,7,5,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step85182 : Forces 13 101 10 [1,9,4,0,6,0,7,5,0,3,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step85183 : Forces 13 101 10 [1,0,4,9,6,0,7,5,0,3,8,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step85184 : Forces 13 101 10 [1,0,4,0,6,9,7,5,0,3,8,2] [] Required := by
  refine priced 10005 [(128,p 0x64c4a0624e312614929120831a3082),(257,p 0x64c4a0624e292612929120831a3082),(769,p 0x13252812938b10830e1882),(769,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step85185 : Forces 13 101 10 [1,0,4,0,6,0,7,5,9,3,8,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step41052 : Forces 13 101 9 [1,0,4,0,6,0,7,5,0,3,8,2] [] Required := by
  refine splitGap ?_ step85181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step85182⟩, True.intro⟩, step85183⟩, True.intro⟩, step85184⟩, True.intro⟩, True.intro⟩, step85185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18488 : Forces 13 101 8 [1,0,4,0,6,0,7,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step41047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41048⟩, True.intro⟩, step41049⟩, True.intro⟩, step41050⟩, True.intro⟩, True.intro⟩, step41051⟩, True.intro⟩, step41052⟩, True.intro⟩
  decide +kernel

theorem step18489 : Forces 13 101 8 [1,0,4,0,6,0,0,5,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f1483162882),(1,p 0x3262d431692688e628d1083122082),(1,p 0x64c5a889e318a14840e1882)] ?_
  decide +kernel

theorem step41053 : Forces 13 101 9 [1,0,4,0,6,0,0,5,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step41054 : Forces 13 101 9 [1,8,4,0,6,0,0,5,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step41055 : Forces 13 101 9 [1,0,4,8,6,0,0,5,0,3,7,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step224988 : Forces 13 101 12 [1,0,4,0,6,8,0,5,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step224989 : Forces 13 101 12 [1,11,4,0,6,8,0,5,0,3,7,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step224990 : Forces 13 101 12 [1,0,4,11,6,8,0,5,0,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step224991 : Forces 13 101 12 [1,0,4,0,6,8,11,5,0,3,7,2] [] Required := by
  refine priced 40 [(4,p 0xc94940d14830e1882),(1,p 0xa92940d14830e1882),(4,p 0xa92940b10830e1882),(1,p 0x12948b10830e1882)] ?_
  decide +kernel

theorem step224992 : Forces 13 101 12 [1,0,4,0,6,8,0,5,11,3,7,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step146463 : Forces 13 101 11 [1,0,4,0,6,8,0,5,0,3,7,2] [] Required := by
  refine splitGap ?_ step224988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step224989⟩, True.intro⟩, step224990⟩, True.intro⟩, True.intro⟩, step224991⟩, True.intro⟩, step224992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85186 : Forces 13 101 10 [1,0,4,0,6,8,0,5,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step146463
  decide +kernel

theorem step41056 : Forces 13 101 9 [1,0,4,0,6,8,0,5,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step85186
  decide +kernel

theorem step224993 : Forces 13 101 12 [1,0,4,0,6,0,8,5,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step224994 : Forces 13 101 12 [1,11,4,0,6,0,8,5,0,3,7,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step224995 : Forces 13 101 12 [1,0,4,11,6,0,8,5,0,3,7,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0624e448314418818c3162882),(1667,p 0x18c60a1082)] ?_
  decide +kernel

theorem step224996 : Forces 13 101 12 [1,0,4,0,6,11,8,5,0,3,7,2] [] Required := by
  refine priced 10000 [(214,p 0x64c4a0624e29261292911c83162882),(143,p 0x1931281493911c83162882),(1786,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step224997 : Forces 13 101 12 [1,0,4,0,6,0,8,5,11,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step146464 : Forces 13 101 11 [1,0,4,0,6,0,8,5,0,3,7,2] [] Required := by
  refine splitGap ?_ step224993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step224994⟩, True.intro⟩, step224995⟩, True.intro⟩, step224996⟩, True.intro⟩, True.intro⟩, step224997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85187 : Forces 13 101 10 [1,0,4,0,6,0,8,5,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step146464
  decide +kernel

theorem step41057 : Forces 13 101 9 [1,0,4,0,6,0,8,5,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step85187
  decide +kernel

theorem step41058 : Forces 13 101 9 [1,0,4,0,6,0,0,5,8,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step18490 : Forces 13 101 8 [1,0,4,0,6,0,0,5,0,3,7,2] [] Required := by
  refine splitGap ?_ step41053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41054⟩, True.intro⟩, step41055⟩, True.intro⟩, step41056⟩, step41057⟩, True.intro⟩, step41058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8523 : Forces 13 101 7 [1,0,4,0,6,0,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step18484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18485⟩, True.intro⟩, step18486⟩, True.intro⟩, step18487⟩, step18488⟩, True.intro⟩, step18489⟩, True.intro⟩, step18490⟩, True.intro⟩
  decide +kernel

theorem step18491 : Forces 13 101 8 [1,0,4,0,0,6,0,5,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step85188 : Forces 13 101 10 [1,7,4,0,0,6,0,5,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step85189 : Forces 13 101 10 [1,7,4,9,0,6,0,5,0,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d454a4a0990730f18a40c51852882942),(750,p 0x64c5a8a94941320e61a2948),(416,p 0x64c5a8a94941120e61a2948),(334,p 0x64c5a8a9494111ce61a2948),(250,p 0x64c5a899294111ce61a2948),(333,p 0x19316a264a501ce71a2948)] ?_
  decide +kernel

theorem step146465 : Forces 13 101 11 [1,7,4,0,9,6,0,5,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146466 : Forces 13 101 11 [1,7,4,10,9,6,0,5,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step146467 : Forces 13 101 11 [1,7,4,0,9,6,10,5,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step146468 : Forces 13 101 11 [1,7,4,0,9,6,0,5,10,3,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step146469 : Forces 13 101 11 [1,7,4,0,9,6,0,5,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step85190 : Forces 13 101 10 [1,7,4,0,9,6,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step146465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146466⟩, True.intro⟩, True.intro⟩, step146467⟩, True.intro⟩, step146468⟩, True.intro⟩, step146469⟩, True.intro⟩
  decide +kernel

theorem step85191 : Forces 13 101 10 [1,7,4,0,0,6,9,5,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281e58841842082102),(1,p 0x3262d454a4a07962106)] ?_
  decide +kernel

theorem step85192 : Forces 13 101 10 [1,7,4,0,0,6,0,5,9,3,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step85193 : Forces 13 101 10 [1,7,4,0,0,6,0,5,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step41059 : Forces 13 101 9 [1,7,4,0,0,6,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step85188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85189⟩, step85190⟩, True.intro⟩, step85191⟩, True.intro⟩, step85192⟩, True.intro⟩, step85193⟩, True.intro⟩
  decide +kernel

theorem step18492 : Forces 13 101 8 [1,7,4,0,0,6,0,5,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41059
  decide +kernel

theorem step18493 : Forces 13 101 8 [1,0,4,7,0,6,0,5,0,3,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step41060 : Forces 13 101 9 [1,0,4,0,7,6,0,5,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step41061 : Forces 13 101 9 [1,8,4,0,7,6,0,5,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step41062 : Forces 13 101 9 [1,0,4,8,7,6,0,5,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step41063 : Forces 13 101 9 [1,0,4,0,7,6,8,5,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step41064 : Forces 13 101 9 [1,0,4,0,7,6,0,5,8,3,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step41065 : Forces 13 101 9 [1,0,4,0,7,6,0,5,0,3,8,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step18494 : Forces 13 101 8 [1,0,4,0,7,6,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step41060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41061⟩, True.intro⟩, step41062⟩, True.intro⟩, True.intro⟩, step41063⟩, True.intro⟩, step41064⟩, True.intro⟩, step41065⟩, True.intro⟩
  decide +kernel

theorem step18495 : Forces 13 101 8 [1,0,4,0,0,6,7,5,0,3,0,2] [] Required := by
  refine priced 10000 [(147,p 0x64c5a8c98940c49c624c45120831e3882),(147,p 0x64c5a8c98940c49c624c45120831a3082),(147,p 0x64c5a8c98940a49c524c45120831a3082),(735,p 0x19316a2a525034910830e1882),(589,p 0x64c5a84a5234910830e1882)] ?_
  decide +kernel

theorem step18496 : Forces 13 101 8 [1,0,4,0,0,6,0,5,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f1483162882),(1,p 0x3262d431692641cc3cd1083122082),(1,p 0x64c5a888e730d14840e1882)] ?_
  decide +kernel

theorem step18497 : Forces 13 101 8 [1,0,4,0,0,6,0,5,0,3,7,2] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc44d1883122082),(1,p 0x25292239cc34910830e1882)] ?_
  decide +kernel

theorem step8524 : Forces 13 101 7 [1,0,4,0,0,6,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step18491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18492⟩, True.intro⟩, step18493⟩, step18494⟩, True.intro⟩, step18495⟩, True.intro⟩, step18496⟩, True.intro⟩, step18497⟩, True.intro⟩
  decide +kernel

theorem step18498 : Forces 13 101 8 [1,0,4,0,0,0,6,5,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f1483162882),(1,p 0xc98b51925281293913cd1083122082),(1,p 0x19316a264a503cd14840e1882)] ?_
  decide +kernel

theorem step18499 : Forces 13 101 8 [1,7,4,0,0,0,6,5,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step18500 : Forces 13 101 8 [1,0,4,7,0,0,6,5,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step41066 : Forces 13 101 9 [1,0,4,0,7,0,6,5,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step41067 : Forces 13 101 9 [1,8,4,0,7,0,6,5,0,3,0,2] [] Required := by
  refine priced 10002 [(290,p 0x3262d464a4a0524e44831468a41852082902),(507,p 0x3262d464a4a0524e44831458a41842082102),(725,p 0x3262d454a4a04a4e44831458a41842082102),(579,p 0x64c5a8318c)] ?_
  decide +kernel

theorem step41068 : Forces 13 101 9 [1,0,4,8,7,0,6,5,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step41069 : Forces 13 101 9 [1,0,4,0,7,8,6,5,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41070 : Forces 13 101 9 [1,0,4,0,7,0,6,5,8,3,0,2] [] Required := by
  refine collision 6 8 8 10 11 ?_
  decide +kernel

theorem step41071 : Forces 13 101 9 [1,0,4,0,7,0,6,5,0,3,8,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step18501 : Forces 13 101 8 [1,0,4,0,7,0,6,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step41066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41067⟩, True.intro⟩, step41068⟩, True.intro⟩, step41069⟩, True.intro⟩, True.intro⟩, step41070⟩, True.intro⟩, step41071⟩, True.intro⟩
  decide +kernel

theorem step18502 : Forces 13 101 8 [1,0,4,0,0,7,6,5,0,3,0,2] [] Required := by
  refine priced 10000 [(147,p 0x64c5a8c98940c49c624c45120831e3882),(147,p 0x64c5a8c98940c49c624c45120831a3082),(147,p 0x64c5a8c98940a49c524c45120831a3082),(735,p 0x19316a2a525034910830e1882),(589,p 0x64c5a84a5234910830e1882)] ?_
  decide +kernel

theorem step18503 : Forces 13 101 8 [1,0,4,0,0,0,6,5,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f1483162882),(1,p 0x19316a18b4913cd1083122082),(1,p 0x3262d43cd14840e1882)] ?_
  decide +kernel

theorem step18504 : Forces 13 101 8 [1,0,4,0,0,0,6,5,0,3,7,2] [] Required := by
  refine priced 10003 [(278,p 0x1931281893934511c83162882),(625,p 0x19312814939144d1483122082),(139,p 0x12949134910830e1882),(1736,p 0x34b10840a1082)] ?_
  decide +kernel

theorem step8525 : Forces 13 101 7 [1,0,4,0,0,0,6,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step18498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18499⟩, True.intro⟩, step18500⟩, step18501⟩, step18502⟩, True.intro⟩, True.intro⟩, step18503⟩, True.intro⟩, step18504⟩, True.intro⟩
  decide +kernel

theorem step8526 : Forces 13 101 7 [1,0,4,0,0,0,0,5,6,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f1483162882),(1,p 0x64c5a862d24d13cd1083122082),(1,p 0xc98b5113cd14840e1882)] ?_
  decide +kernel

theorem step18505 : Forces 13 101 8 [1,0,4,0,0,0,0,5,0,3,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504d344f1483162882),(1,p 0x324a504d13cd1083122082),(1,p 0x99294113cd14840e1882)] ?_
  decide +kernel

theorem step18506 : Forces 13 101 8 [1,7,4,0,0,0,0,5,0,3,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step18507 : Forces 13 101 8 [1,0,4,7,0,0,0,5,0,3,6,2] [] Required := by
  refine collision 2 4 9 12 11 ?_
  decide +kernel

theorem step146470 : Forces 13 101 11 [1,0,4,0,7,0,0,5,0,3,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step146471 : Forces 13 101 11 [1,10,4,0,7,0,0,5,0,3,6,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step146472 : Forces 13 101 11 [1,0,4,10,7,0,0,5,0,3,6,2] [] Required := by
  refine priced 10000 [(48,p 0xc989417549314418820c31a3082),(104,p 0xc98941754931439881cc31a3082),(48,p 0xc98941754831439881cc31a3082),(19,p 0xc98941744831439881cc3162882),(200,p 0xc989417448314318818c3162882),(200,p 0xc989415448314318818c3162882),(19,p 0xc969415448314318818c3162882),(19,p 0x64b4a08a2398a18c4162882),(57,p 0x325a504511cc5122082),(38,p 0x3252504511cc5122082),(19,p 0x2a525045118c5122082),(915,p 0x525244f18c50e1882)] ?_
  decide +kernel

theorem step318261 : Forces 13 101 13 [1,0,4,0,7,10,0,5,0,3,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step318262 : Forces 13 101 13 [1,12,4,0,7,10,0,5,0,3,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step318263 : Forces 13 101 13 [1,0,4,12,7,10,0,5,0,3,6,2] [] Required := by
  refine priced 10000 [(1071,p 0x1931282641cc20e5162882),(358,p 0x1294911ce60e1882)] ?_
  decide +kernel

theorem step318264 : Forces 13 101 13 [1,0,4,0,7,10,12,5,0,3,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step318265 : Forces 13 101 13 [1,0,4,0,7,10,0,5,12,3,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step224998 : Forces 13 101 12 [1,0,4,0,7,10,0,5,0,3,6,2] [] Required := by
  refine splitGap ?_ step318261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318262⟩, True.intro⟩, step318263⟩, True.intro⟩, True.intro⟩, step318264⟩, True.intro⟩, step318265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146473 : Forces 13 101 11 [1,0,4,0,7,10,0,5,0,3,6,2] [] Required := by
  refine advance 9 12 ?_ step224998
  decide +kernel

theorem step318266 : Forces 13 101 13 [1,0,4,0,7,0,10,5,0,3,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step318267 : Forces 13 101 13 [1,12,4,0,7,0,10,5,0,3,6,2] [] Required := by
  refine priced 10004 [(455,p 0x64c4a0524e44831468c41852082902),(909,p 0xc9494111cc5162906),(1818,p 0x63182108)] ?_
  decide +kernel

theorem step318268 : Forces 13 101 13 [1,0,4,12,7,0,10,5,0,3,6,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0624e44831439881cc3162882),(1667,p 0x18c60a1082)] ?_
  decide +kernel

theorem step387312 : Forces 13 101 14 [1,0,4,0,7,12,10,5,0,3,6,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step448196 : Forces 13 101 17 [1,13,4,0,7,12,10,5,0,3,6,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step448197 : Forces 13 101 17 [1,13,4,16,7,12,10,5,0,3,6,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step448198 : Forces 13 101 17 [1,13,4,0,7,12,10,5,16,3,6,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step441164 : Forces 13 101 16 [1,13,4,0,7,12,10,5,0,3,6,2] [] Required := by
  refine splitGap ?_ step448196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424037 : Forces 13 101 15 [1,13,4,0,7,12,10,5,0,3,6,2] [] Required := by
  refine advance 6 8 ?_ step441164
  decide +kernel

theorem step387313 : Forces 13 101 14 [1,13,4,0,7,12,10,5,0,3,6,2] [] Required := by
  refine advance 0 2 ?_ step424037
  decide +kernel

theorem step387314 : Forces 13 101 14 [1,0,4,13,7,12,10,5,0,3,6,2] [] Required := by
  refine priced 10000 [(833,p 0x3262502927162882),(834,p 0x29290e1882)] ?_
  decide +kernel

theorem step387315 : Forces 13 101 14 [1,0,4,0,7,12,10,5,13,3,6,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step318269 : Forces 13 101 13 [1,0,4,0,7,12,10,5,0,3,6,2] [] Required := by
  refine splitGap ?_ step387312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387313⟩, True.intro⟩, step387314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318270 : Forces 13 101 13 [1,0,4,0,7,0,10,5,12,3,6,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step224999 : Forces 13 101 12 [1,0,4,0,7,0,10,5,0,3,6,2] [] Required := by
  refine splitGap ?_ step318266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318267⟩, True.intro⟩, step318268⟩, True.intro⟩, step318269⟩, True.intro⟩, True.intro⟩, step318270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146474 : Forces 13 101 11 [1,0,4,0,7,0,10,5,0,3,6,2] [] Required := by
  refine advance 9 12 ?_ step224999
  decide +kernel

theorem step146475 : Forces 13 101 11 [1,0,4,0,7,0,0,5,10,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step85194 : Forces 13 101 10 [1,0,4,0,7,0,0,5,0,3,6,2] [] Required := by
  refine splitGap ?_ step146470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step146471⟩, True.intro⟩, step146472⟩, True.intro⟩, step146473⟩, step146474⟩, True.intro⟩, step146475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41072 : Forces 13 101 9 [1,0,4,0,7,0,0,5,0,3,6,2] [] Required := by
  refine advance 9 11 ?_ step85194
  decide +kernel

theorem step18508 : Forces 13 101 8 [1,0,4,0,7,0,0,5,0,3,6,2] [] Required := by
  refine advance 10 12 ?_ step41072
  decide +kernel

theorem step18509 : Forces 13 101 8 [1,0,4,0,0,7,0,5,0,3,6,2] [] Required := by
  refine priced 10000 [(1000,p 0x1931282641cc44d1883122082),(333,p 0x1525282239cc34910830e1882),(667,p 0x2239cc34910830e1882)] ?_
  decide +kernel

theorem step18510 : Forces 13 101 8 [1,0,4,0,0,0,7,5,0,3,6,2] [] Required := by
  refine priced 10003 [(278,p 0x1931281893934511c83162882),(625,p 0x19312814939144d1483122082),(139,p 0x12949134910830e1882),(1736,p 0x34b10840a1082)] ?_
  decide +kernel

theorem step18511 : Forces 13 101 8 [1,0,4,0,0,0,0,5,7,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f1483162882),(1,p 0x4d13cd1083122082),(1,p 0x113cd14840e1882)] ?_
  decide +kernel

theorem step8527 : Forces 13 101 7 [1,0,4,0,0,0,0,5,0,3,6,2] [] Required := by
  refine splitGap ?_ step18505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18506⟩, True.intro⟩, step18507⟩, step18508⟩, step18509⟩, step18510⟩, True.intro⟩, step18511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3251 : Forces 13 101 6 [1,0,4,0,0,0,0,5,0,3,0,2] [] Required := by
  refine splitGap ?_ step8520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8521⟩, True.intro⟩, step8522⟩, step8523⟩, step8524⟩, step8525⟩, True.intro⟩, step8526⟩, True.intro⟩, step8527⟩, True.intro⟩
  decide +kernel

theorem step3252 : Forces 13 101 6 [1,0,4,0,0,0,0,0,5,3,0,2] [] Required := by
  refine priced 10003 [(179,p 0x19316a18b49955544f18831a3082),(178,p 0x19316a18b4955533cd1883162882),(536,p 0x19316a18b4954d13cb1483122082),(536,p 0x19316a18b4954cf3cb14830e1882),(178,p 0xc98b5133cf34910830e1882),(179,p 0x62d644f3cd10840e1882)] ?_
  decide +kernel

end Pure13L101
