import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41348 : Forces 13 101 9 [1,5,0,0,0,4,7,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step85618 : Forces 13 101 10 [1,5,8,0,0,4,7,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step85619 : Forces 13 101 10 [1,5,8,9,0,4,7,0,0,3,0,2] [] Required := by
  refine priced 10007 [(313,p 0x3262d465929071483111ca40e51862883142),(833,p 0x64c5a8aaa420e21061a2948),(1042,p 0x3262d455121071a2948)] ?_
  decide +kernel

theorem step85620 : Forces 13 101 10 [1,5,8,0,9,4,7,0,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step85621 : Forces 13 101 10 [1,5,8,0,0,4,7,9,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281e58841842082102),(1,p 0x3262d454a4a07962106)] ?_
  decide +kernel

theorem step85622 : Forces 13 101 10 [1,5,8,0,0,4,7,0,9,3,0,2] [] Required := by
  refine priced 9999 [(269,p 0x3262d4316932520e29062678e41862083102),(90,p 0x3262d431692a520e29062268a41842082102),(839,p 0x3262d431692a4a0e21061e68841842082102),(568,p 0x3262d421081a2108)] ?_
  decide +kernel

theorem step85623 : Forces 13 101 10 [1,5,8,0,0,4,7,0,0,3,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step41349 : Forces 13 101 9 [1,5,8,0,0,4,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85619⟩, step85620⟩, True.intro⟩, True.intro⟩, step85621⟩, step85622⟩, True.intro⟩, step85623⟩, True.intro⟩
  decide +kernel

theorem step85624 : Forces 13 101 10 [1,5,0,8,0,4,7,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step85625 : Forces 13 101 10 [1,5,9,8,0,4,7,0,0,3,0,2] [] Required := by
  refine priced 10007 [(313,p 0x3262d465929071483111ca40e51862883142),(833,p 0x64c5a8aaa420e21061a2948),(1042,p 0x3262d455121071a2948)] ?_
  decide +kernel

theorem step85626 : Forces 13 101 10 [1,5,0,8,9,4,7,0,0,3,0,2] [] Required := by
  refine priced 10003 [(455,p 0x3262d4659290714830841442083c618830c2),(454,p 0xc98b51954841c420c2c418820c2),(909,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step146882 : Forces 13 101 11 [1,5,0,8,0,4,7,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146883 : Forces 13 101 11 [1,5,10,8,0,4,7,9,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step146884 : Forces 13 101 11 [1,5,0,8,10,4,7,9,0,3,0,2] [] Required := by
  refine priced 10006 [(152,p 0xc98b519312818938a498524a3c718838c2),(303,p 0xc98b519312818938a498524a34618830c2),(1363,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step146885 : Forces 13 101 11 [1,5,0,8,0,4,7,9,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step424176 : Forces 13 101 15 [1,5,0,8,0,4,7,9,0,3,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424177 : Forces 13 101 15 [1,5,14,8,0,4,7,9,0,3,10,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step450271 : Forces 13 101 18 [1,5,0,8,14,4,7,9,0,3,10,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450272 : Forces 13 101 18 [1,5,17,8,14,4,7,9,0,3,10,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step450273 : Forces 13 101 18 [1,5,0,8,14,4,7,9,17,3,10,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step448250 : Forces 13 101 17 [1,5,0,8,14,4,7,9,0,3,10,2] [] Required := by
  refine splitGap ?_ step450271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441279 : Forces 13 101 16 [1,5,0,8,14,4,7,9,0,3,10,2] [] Required := by
  refine advance 6 8 ?_ step448250
  decide +kernel

theorem step424178 : Forces 13 101 15 [1,5,0,8,14,4,7,9,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step441279
  decide +kernel

theorem step424179 : Forces 13 101 15 [1,5,0,8,0,4,7,9,14,3,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step387437 : Forces 13 101 14 [1,5,0,8,0,4,7,9,0,3,10,2] [] Required := by
  refine splitGap ?_ step424176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424177⟩, True.intro⟩, step424178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318417 : Forces 13 101 13 [1,5,0,8,0,4,7,9,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387437
  decide +kernel

theorem step225159 : Forces 13 101 12 [1,5,0,8,0,4,7,9,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318417
  decide +kernel

theorem step146886 : Forces 13 101 11 [1,5,0,8,0,4,7,9,0,3,10,2] [] Required := by
  refine advance 5 7 ?_ step225159
  decide +kernel

theorem step85627 : Forces 13 101 10 [1,5,0,8,0,4,7,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step146882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146883⟩, True.intro⟩, step146884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146885⟩, True.intro⟩, step146886⟩, True.intro⟩
  decide +kernel

theorem step85628 : Forces 13 101 10 [1,5,0,8,0,4,7,0,9,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step85629 : Forces 13 101 10 [1,5,0,8,0,4,7,0,0,3,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step41350 : Forces 13 101 9 [1,5,0,8,0,4,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85625⟩, True.intro⟩, step85626⟩, True.intro⟩, True.intro⟩, step85627⟩, step85628⟩, True.intro⟩, step85629⟩, True.intro⟩
  decide +kernel

theorem step41351 : Forces 13 101 9 [1,5,0,0,8,4,7,0,0,3,0,2] [] Required := by
  refine priced 10005 [(104,p 0x64c5a8cb2620e29061482913c718838c2),(313,p 0x64c5a8cb2620e29061482913c618830c2),(625,p 0x19316a2a890838d1c318818c2),(833,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step85630 : Forces 13 101 10 [1,5,0,0,0,4,7,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step85631 : Forces 13 101 10 [1,5,9,0,0,4,7,8,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step146887 : Forces 13 101 11 [1,5,0,9,0,4,7,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146888 : Forces 13 101 11 [1,5,10,9,0,4,7,8,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step146889 : Forces 13 101 11 [1,5,0,9,10,4,7,8,0,3,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step146890 : Forces 13 101 11 [1,5,0,9,0,4,7,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step146891 : Forces 13 101 11 [1,5,0,9,0,4,7,8,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step85632 : Forces 13 101 10 [1,5,0,9,0,4,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146888⟩, True.intro⟩, step146889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146890⟩, True.intro⟩, step146891⟩, True.intro⟩
  decide +kernel

theorem step85633 : Forces 13 101 10 [1,5,0,0,9,4,7,8,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step85634 : Forces 13 101 10 [1,5,0,0,0,4,7,8,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step85635 : Forces 13 101 10 [1,5,0,0,0,4,7,8,0,3,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step41352 : Forces 13 101 9 [1,5,0,0,0,4,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85631⟩, step85632⟩, step85633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85634⟩, True.intro⟩, step85635⟩, True.intro⟩
  decide +kernel

theorem step41353 : Forces 13 101 9 [1,5,0,0,0,4,7,0,8,3,0,2] [] Required := by
  refine collision 5 7 8 10 11 ?_
  decide +kernel

theorem step41354 : Forces 13 101 9 [1,5,0,0,0,4,7,0,0,3,8,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step18689 : Forces 13 101 8 [1,5,0,0,0,4,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41349⟩, step41350⟩, step41351⟩, True.intro⟩, True.intro⟩, step41352⟩, step41353⟩, True.intro⟩, step41354⟩, True.intro⟩
  decide +kernel

theorem step41355 : Forces 13 101 9 [1,5,0,0,0,4,0,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step85636 : Forces 13 101 10 [1,5,8,0,0,4,0,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step85637 : Forces 13 101 10 [1,5,8,9,0,4,0,7,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step85638 : Forces 13 101 10 [1,5,8,0,9,4,0,7,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step85639 : Forces 13 101 10 [1,5,8,0,0,4,9,7,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step85640 : Forces 13 101 10 [1,5,8,0,0,4,0,7,9,3,0,2] [] Required := by
  refine priced 10001 [(431,p 0x3262d4316918b41528e62268c41862083102),(86,p 0x19316a18b49528e62268a41842082102),(604,p 0x19316a18b49320e61e68841842082102),(603,p 0xc98b50f1ce61a2108)] ?_
  decide +kernel

theorem step85641 : Forces 13 101 10 [1,5,8,0,0,4,0,7,0,3,9,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step41356 : Forces 13 101 9 [1,5,8,0,0,4,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step85636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85637⟩, step85638⟩, True.intro⟩, step85639⟩, True.intro⟩, step85640⟩, True.intro⟩, step85641⟩, True.intro⟩
  decide +kernel

theorem step85642 : Forces 13 101 10 [1,5,0,8,0,4,0,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85643 : Forces 13 101 10 [1,5,9,8,0,4,0,7,0,3,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8c94941120e61e3148),(1111,p 0x64c5a8a94941120e61e3148),(555,p 0x64c5a8a9494111ce61a2948)] ?_
  decide +kernel

theorem step146892 : Forces 13 101 11 [1,5,0,8,9,4,0,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step146893 : Forces 13 101 11 [1,5,10,8,9,4,0,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step146894 : Forces 13 101 11 [1,5,0,8,9,4,10,7,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step146895 : Forces 13 101 11 [1,5,0,8,9,4,0,7,10,3,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step146896 : Forces 13 101 11 [1,5,0,8,9,4,0,7,0,3,10,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step85644 : Forces 13 101 10 [1,5,0,8,9,4,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146894⟩, True.intro⟩, step146895⟩, True.intro⟩, step146896⟩, True.intro⟩
  decide +kernel

theorem step146897 : Forces 13 101 11 [1,5,0,8,0,4,9,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146898 : Forces 13 101 11 [1,5,10,8,0,4,9,7,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step146899 : Forces 13 101 11 [1,5,0,8,10,4,9,7,0,3,0,2] [] Required := by
  refine priced 10006 [(152,p 0xc98b519312818938a498524a3c718838c2),(303,p 0xc98b519312818938a498524a34618830c2),(1363,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step146900 : Forces 13 101 11 [1,5,0,8,0,4,9,7,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step146901 : Forces 13 101 11 [1,5,0,8,0,4,9,7,0,3,10,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step85645 : Forces 13 101 10 [1,5,0,8,0,4,9,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146898⟩, True.intro⟩, step146899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146900⟩, True.intro⟩, step146901⟩, True.intro⟩
  decide +kernel

theorem step85646 : Forces 13 101 10 [1,5,0,8,0,4,0,7,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step146902 : Forces 13 101 11 [1,5,0,8,0,4,0,7,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step146903 : Forces 13 101 11 [1,5,10,8,0,4,0,7,0,3,9,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step146904 : Forces 13 101 11 [1,5,0,8,10,4,0,7,0,3,9,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step146905 : Forces 13 101 11 [1,5,0,8,0,4,10,7,0,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step146906 : Forces 13 101 11 [1,5,0,8,0,4,0,7,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85647 : Forces 13 101 10 [1,5,0,8,0,4,0,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step146902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146903⟩, True.intro⟩, step146904⟩, True.intro⟩, step146905⟩, True.intro⟩, step146906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41357 : Forces 13 101 9 [1,5,0,8,0,4,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step85642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85643⟩, True.intro⟩, step85644⟩, True.intro⟩, step85645⟩, True.intro⟩, step85646⟩, True.intro⟩, step85647⟩, True.intro⟩
  decide +kernel

theorem step85648 : Forces 13 101 10 [1,5,0,0,8,4,0,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step146907 : Forces 13 101 11 [1,5,9,0,8,4,0,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146908 : Forces 13 101 11 [1,5,9,10,8,4,0,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step146909 : Forces 13 101 11 [1,5,9,0,8,4,10,7,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step146910 : Forces 13 101 11 [1,5,9,0,8,4,0,7,10,3,0,2] [] Required := by
  refine priced 40 [(3,p 0x19316a18b48c5a0a92730839468c41862083102),(4,p 0x3262d44473982108),(1,p 0x39ce)] ?_
  decide +kernel

theorem step146911 : Forces 13 101 11 [1,5,9,0,8,4,0,7,0,3,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step85649 : Forces 13 101 10 [1,5,9,0,8,4,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146908⟩, True.intro⟩, True.intro⟩, step146909⟩, True.intro⟩, step146910⟩, True.intro⟩, step146911⟩, True.intro⟩
  decide +kernel

theorem step146912 : Forces 13 101 11 [1,5,0,9,8,4,0,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step146913 : Forces 13 101 11 [1,5,10,9,8,4,0,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step146914 : Forces 13 101 11 [1,5,0,9,8,4,10,7,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step146915 : Forces 13 101 11 [1,5,0,9,8,4,0,7,10,3,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step146916 : Forces 13 101 11 [1,5,0,9,8,4,0,7,0,3,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step85650 : Forces 13 101 10 [1,5,0,9,8,4,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146914⟩, True.intro⟩, step146915⟩, True.intro⟩, step146916⟩, True.intro⟩
  decide +kernel

theorem step85651 : Forces 13 101 10 [1,5,0,0,8,4,9,7,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step85652 : Forces 13 101 10 [1,5,0,0,8,4,0,7,9,3,0,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step85653 : Forces 13 101 10 [1,5,0,0,8,4,0,7,0,3,9,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step41358 : Forces 13 101 9 [1,5,0,0,8,4,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step85648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85649⟩, step85650⟩, True.intro⟩, True.intro⟩, step85651⟩, True.intro⟩, step85652⟩, True.intro⟩, step85653⟩, True.intro⟩
  decide +kernel

theorem step85654 : Forces 13 101 10 [1,5,0,0,0,4,8,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step85655 : Forces 13 101 10 [1,5,9,0,0,4,8,7,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step146917 : Forces 13 101 11 [1,5,0,9,0,4,8,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146918 : Forces 13 101 11 [1,5,10,9,0,4,8,7,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step146919 : Forces 13 101 11 [1,5,0,9,10,4,8,7,0,3,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step146920 : Forces 13 101 11 [1,5,0,9,0,4,8,7,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step146921 : Forces 13 101 11 [1,5,0,9,0,4,8,7,0,3,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step85656 : Forces 13 101 10 [1,5,0,9,0,4,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146918⟩, True.intro⟩, step146919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146920⟩, True.intro⟩, step146921⟩, True.intro⟩
  decide +kernel

theorem step85657 : Forces 13 101 10 [1,5,0,0,9,4,8,7,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step85658 : Forces 13 101 10 [1,5,0,0,0,4,8,7,9,3,0,2] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step85659 : Forces 13 101 10 [1,5,0,0,0,4,8,7,0,3,9,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step41359 : Forces 13 101 9 [1,5,0,0,0,4,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step85654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85655⟩, step85656⟩, step85657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85658⟩, True.intro⟩, step85659⟩, True.intro⟩
  decide +kernel

theorem step41360 : Forces 13 101 9 [1,5,0,0,0,4,0,7,8,3,0,2] [] Required := by
  refine priced 10001 [(455,p 0x64c5a862d231682a51cc44f34518828c2),(681,p 0x64c5a862d231682a41cc3cd2c418820c2),(228,p 0x64c5a839ce3491c318818c2)] ?_
  decide +kernel

theorem step85660 : Forces 13 101 10 [1,5,0,0,0,4,0,7,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step85661 : Forces 13 101 10 [1,5,9,0,0,4,0,7,0,3,8,2] [] Required := by
  refine priced 8 [(1,p 0xc94941120e61e68841842082102),(1,p 0x14948f1ce61a2108),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step318418 : Forces 13 101 13 [1,5,0,9,0,4,0,7,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step318419 : Forces 13 101 13 [1,5,12,9,0,4,0,7,0,3,8,2] [] Required := by
  refine priced 9 [(1,p 0xc94941120e61e3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step424180 : Forces 13 101 15 [1,5,0,9,12,4,0,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step441280 : Forces 13 101 16 [1,5,14,9,12,4,0,7,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step441281 : Forces 13 101 16 [1,5,14,9,12,4,15,7,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step441282 : Forces 13 101 16 [1,5,14,9,12,4,0,7,15,3,8,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step424181 : Forces 13 101 15 [1,5,14,9,12,4,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step441280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441281⟩, True.intro⟩, step441282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424182 : Forces 13 101 15 [1,5,0,9,12,4,14,7,0,3,8,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step424183 : Forces 13 101 15 [1,5,0,9,12,4,0,7,14,3,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step387438 : Forces 13 101 14 [1,5,0,9,12,4,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step424180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424182⟩, True.intro⟩, step424183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318420 : Forces 13 101 13 [1,5,0,9,12,4,0,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387438
  decide +kernel

theorem step424184 : Forces 13 101 15 [1,5,0,9,0,4,12,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424185 : Forces 13 101 15 [1,5,14,9,0,4,12,7,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step424186 : Forces 13 101 15 [1,5,0,9,14,4,12,7,0,3,8,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step424187 : Forces 13 101 15 [1,5,0,9,0,4,12,7,14,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step387439 : Forces 13 101 14 [1,5,0,9,0,4,12,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step424184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424185⟩, True.intro⟩, step424186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318421 : Forces 13 101 13 [1,5,0,9,0,4,12,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387439
  decide +kernel

theorem step318422 : Forces 13 101 13 [1,5,0,9,0,4,0,7,12,3,8,2] [] Required := by
  refine priced 9996 [(45,p 0x172ce62641483c618830c2),(128,p 0x172ce622414834618830c2),(45,p 0x1528e622394834618830c2),(21,p 0x1120e622394834418820c2),(12,p 0x1120e622314824418820c2),(907,p 0x1120e61e314824418820c2),(21,p 0x1120e61e314824318818c2),(317,p 0x1120e61e31481c318818c2),(66,p 0x448398314a1c318818c2),(140,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step225160 : Forces 13 101 12 [1,5,0,9,0,4,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step318418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318419⟩, True.intro⟩, step318420⟩, True.intro⟩, step318421⟩, True.intro⟩, step318422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146922 : Forces 13 101 11 [1,5,0,9,0,4,0,7,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225160
  decide +kernel

theorem step85662 : Forces 13 101 10 [1,5,0,9,0,4,0,7,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146922
  decide +kernel

theorem step85663 : Forces 13 101 10 [1,5,0,0,9,4,0,7,0,3,8,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step85664 : Forces 13 101 10 [1,5,0,0,0,4,9,7,0,3,8,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step85665 : Forces 13 101 10 [1,5,0,0,0,4,0,7,9,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step41361 : Forces 13 101 9 [1,5,0,0,0,4,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step85660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85661⟩, step85662⟩, step85663⟩, True.intro⟩, step85664⟩, True.intro⟩, step85665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18690 : Forces 13 101 8 [1,5,0,0,0,4,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step41355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41356⟩, step41357⟩, step41358⟩, True.intro⟩, step41359⟩, True.intro⟩, step41360⟩, True.intro⟩, step41361⟩, True.intro⟩
  decide +kernel

theorem step18691 : Forces 13 101 8 [1,5,0,0,0,4,0,0,7,3,0,2] [] Required := by
  refine priced 10002 [(294,p 0xc98b50c5a4caa51cc44f34618830c2),(662,p 0xc98b50c5a4aa641cc3cd24418820c2),(294,p 0xc98b50c5a4aa241cc3cd24318818c2),(221,p 0xc98b50c5a4aa239cc3cd24318818c2),(147,p 0x64c5a889e39cc3491c318818c2)] ?_
  decide +kernel

theorem step41362 : Forces 13 101 9 [1,5,0,0,0,4,0,0,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step41363 : Forces 13 101 9 [1,5,8,0,0,4,0,0,0,3,7,2] [] Required := by
  refine priced 10001 [(870,p 0x1955120e61e68841842082102),(434,p 0x5514473986962106),(1305,p 0x5514473986922106),(434,p 0x1544739c6922106),(435,p 0x4c8420314a)] ?_
  decide +kernel

theorem step41364 : Forces 13 101 9 [1,5,0,8,0,4,0,0,0,3,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step41365 : Forces 13 101 9 [1,5,0,0,8,4,0,0,0,3,7,2] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step41366 : Forces 13 101 9 [1,5,0,0,0,4,8,0,0,3,7,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step225161 : Forces 13 101 12 [1,5,0,0,0,4,0,8,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step225162 : Forces 13 101 12 [1,5,11,0,0,4,0,8,0,3,7,2] [] Required := by
  refine priced 10002 [(1429,p 0xc94941120e61e68841842082102),(1428,p 0x12948f1ce61a2108)] ?_
  decide +kernel

theorem step387440 : Forces 13 101 14 [1,5,0,11,0,4,0,8,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step387441 : Forces 13 101 14 [1,5,13,11,0,4,0,8,0,3,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61e3148),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step424188 : Forces 13 101 15 [1,5,0,11,13,4,0,8,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step441283 : Forces 13 101 16 [1,5,14,11,13,4,0,8,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step441284 : Forces 13 101 16 [1,5,14,11,13,4,15,8,0,3,7,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step441285 : Forces 13 101 16 [1,5,14,11,13,4,0,8,15,3,7,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step424189 : Forces 13 101 15 [1,5,14,11,13,4,0,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step441283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441284⟩, True.intro⟩, step441285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441286 : Forces 13 101 16 [1,5,0,11,13,4,14,8,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441287 : Forces 13 101 16 [1,5,15,11,13,4,14,8,0,3,7,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step441288 : Forces 13 101 16 [1,5,0,11,13,4,14,8,15,3,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step424190 : Forces 13 101 15 [1,5,0,11,13,4,14,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step441286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424191 : Forces 13 101 15 [1,5,0,11,13,4,0,8,14,3,7,2] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step387442 : Forces 13 101 14 [1,5,0,11,13,4,0,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step424188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424190⟩, True.intro⟩, step424191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424192 : Forces 13 101 15 [1,5,0,11,0,4,13,8,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424193 : Forces 13 101 15 [1,5,14,11,0,4,13,8,0,3,7,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step424194 : Forces 13 101 15 [1,5,0,11,14,4,13,8,0,3,7,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step424195 : Forces 13 101 15 [1,5,0,11,0,4,13,8,14,3,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step387443 : Forces 13 101 14 [1,5,0,11,0,4,13,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step424192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424193⟩, True.intro⟩, step424194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387444 : Forces 13 101 14 [1,5,0,11,0,4,0,8,13,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step318423 : Forces 13 101 13 [1,5,0,11,0,4,0,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step387440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387441⟩, True.intro⟩, step387442⟩, True.intro⟩, step387443⟩, True.intro⟩, step387444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225163 : Forces 13 101 12 [1,5,0,11,0,4,0,8,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318423
  decide +kernel

theorem step225164 : Forces 13 101 12 [1,5,0,0,11,4,0,8,0,3,7,2] [] Required := by
  refine priced 1 [(1,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step225165 : Forces 13 101 12 [1,5,0,0,0,4,11,8,0,3,7,2] [] Required := by
  refine priced 9999 [(833,p 0x32525034b1c318818c2),(2500,p 0x52523491c318818c2),(2500,p 0x162108)] ?_
  decide +kernel

theorem step225166 : Forces 13 101 12 [1,5,0,0,0,4,0,8,11,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step146923 : Forces 13 101 11 [1,5,0,0,0,4,0,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step225161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225162⟩, step225163⟩, step225164⟩, True.intro⟩, step225165⟩, True.intro⟩, step225166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85666 : Forces 13 101 10 [1,5,0,0,0,4,0,8,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step146923
  decide +kernel

theorem step41367 : Forces 13 101 9 [1,5,0,0,0,4,0,8,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step85666
  decide +kernel

theorem step41368 : Forces 13 101 9 [1,5,0,0,0,4,0,0,8,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step18692 : Forces 13 101 8 [1,5,0,0,0,4,0,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step41362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41363⟩, step41364⟩, step41365⟩, True.intro⟩, step41366⟩, step41367⟩, step41368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
