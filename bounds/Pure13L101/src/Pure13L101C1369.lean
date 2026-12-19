import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3135 : Forces 13 101 6 [1,0,0,4,0,0,0,3,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504d34472905962882),(1,p 0x32cb24a504d13c62904922082),(1,p 0x32ca64a5044f34529038e1882)] ?_
  decide +kernel

theorem step17572 : Forces 13 101 8 [1,5,0,4,0,0,0,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step17573 : Forces 13 101 8 [1,5,7,4,0,0,0,3,0,0,0,2] [] Required := by
  refine priced 10001 [(625,p 0xcb2c9894134d11ca40a51852882942),(313,p 0x1965529282689a2948),(937,p 0x1965325282279a2948)] ?_
  decide +kernel

theorem step17574 : Forces 13 101 8 [1,5,0,4,7,0,0,3,0,0,0,2] [] Required := by
  refine priced 10003 [(215,p 0xcb2c9894154c8314418834618830c2),(108,p 0xcb2c9894154c8314418834518828c2),(537,p 0xcb2c989415448314398834518828c2),(108,p 0xcb2c98941544831439882c518828c2),(322,p 0x19294a22318c)] ?_
  decide +kernel

theorem step39131 : Forces 13 101 9 [1,5,0,4,0,7,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step39132 : Forces 13 101 9 [1,5,8,4,0,7,0,3,0,0,0,2] [] Required := by
  refine priced 5 [(1,p 0x1965529282641cc3462902946)] ?_
  decide +kernel

theorem step39133 : Forces 13 101 9 [1,5,0,4,8,7,0,3,0,0,0,2] [] Required := by
  refine priced 9997 [(294,p 0x65964c4a0a92730939441c834618830c2),(294,p 0x65964c4a0a92730839441c834618830c2),(294,p 0x65964c4a0a92730839441c834518828c2),(1177,p 0x2e5294)] ?_
  decide +kernel

theorem step81777 : Forces 13 101 10 [1,5,0,4,0,7,8,3,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step81778 : Forces 13 101 10 [1,5,9,4,0,7,8,3,0,0,0,2] [] Required := by
  refine collision 1 4 5 8 18 ?_
  decide +kernel

theorem step81779 : Forces 13 101 10 [1,5,0,4,9,7,8,3,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c2c518828c2),(1,p 0x6596494a04a4e24418820c2),(1,p 0x32ca64a501c318818c2)] ?_
  decide +kernel

theorem step81780 : Forces 13 101 10 [1,5,0,4,0,7,8,3,9,0,0,2] [] Required := by
  refine priced 10001 [(357,p 0x32c98a48c520628e294626494834618830c2),(143,p 0x1964c524629029472239482c418820c2),(786,p 0xcb2529229481a314824418820c2),(1071,p 0x62d6)] ?_
  decide +kernel

theorem step142583 : Forces 13 101 11 [1,5,0,4,0,7,8,3,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step142584 : Forces 13 101 11 [1,5,10,4,0,7,8,3,0,9,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step142585 : Forces 13 101 11 [1,5,0,4,10,7,8,3,0,9,0,2] [] Required := by
  refine priced 9993 [(265,p 0x19316a326250312718930a4944a4844818840c2),(177,p 0xc98b519312818938a4984a4a34518828c2),(1151,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step142586 : Forces 13 101 11 [1,5,0,4,0,7,8,3,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step384537 : Forces 13 101 14 [1,5,0,4,0,7,8,3,0,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step384538 : Forces 13 101 14 [1,5,13,4,0,7,8,3,0,9,10,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step384539 : Forces 13 101 14 [1,5,0,4,13,7,8,3,0,9,10,2] [] Required := by
  refine priced 10003 [(256,p 0xc98940b49c4a4c34518828c2),(513,p 0xc94940a49c4a4c34518828c2),(257,p 0xc94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step384540 : Forces 13 101 14 [1,5,0,4,0,7,8,3,13,9,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step313957 : Forces 13 101 13 [1,5,0,4,0,7,8,3,0,9,10,2] [] Required := by
  refine splitGap ?_ step384537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384538⟩, True.intro⟩, step384539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220669 : Forces 13 101 12 [1,5,0,4,0,7,8,3,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step313957
  decide +kernel

theorem step142587 : Forces 13 101 11 [1,5,0,4,0,7,8,3,0,9,10,2] [] Required := by
  refine advance 6 8 ?_ step220669
  decide +kernel

theorem step81781 : Forces 13 101 10 [1,5,0,4,0,7,8,3,0,9,0,2] [] Required := by
  refine splitGap ?_ step142583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142584⟩, True.intro⟩, step142585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142586⟩, True.intro⟩, step142587⟩, True.intro⟩
  decide +kernel

theorem step81782 : Forces 13 101 10 [1,5,0,4,0,7,8,3,0,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step39134 : Forces 13 101 9 [1,5,0,4,0,7,8,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step81777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81778⟩, True.intro⟩, step81779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81780⟩, step81781⟩, step81782⟩, True.intro⟩
  decide +kernel

theorem step39135 : Forces 13 101 9 [1,5,0,4,0,7,0,3,8,0,0,2] [] Required := by
  refine priced 10000 [(571,p 0x659314918a41524e622394834518828c2),(286,p 0x659314918a41524e62231482c518828c2),(286,p 0x659294914a41324e61a314824418820c2),(2000,p 0x5ad6)] ?_
  decide +kernel

theorem step81783 : Forces 13 101 10 [1,5,0,4,0,7,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81784 : Forces 13 101 10 [1,5,9,4,0,7,0,3,0,8,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step81785 : Forces 13 101 10 [1,5,0,4,9,7,0,3,0,8,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step142588 : Forces 13 101 11 [1,5,0,4,0,7,9,3,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step142589 : Forces 13 101 11 [1,5,10,4,0,7,9,3,0,8,0,2] [] Required := by
  refine collision 1 4 5 8 19 ?_
  decide +kernel

theorem step142590 : Forces 13 101 11 [1,5,0,4,10,7,9,3,0,8,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a8a94940a49c4a4c24418820c2),(834,p 0x3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step142591 : Forces 13 101 11 [1,5,0,4,0,7,9,3,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step142592 : Forces 13 101 11 [1,5,0,4,0,7,9,3,0,8,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step81786 : Forces 13 101 10 [1,5,0,4,0,7,9,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step142588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142589⟩, True.intro⟩, step142590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142591⟩, True.intro⟩, step142592⟩, True.intro⟩
  decide +kernel

theorem step81787 : Forces 13 101 10 [1,5,0,4,0,7,0,3,9,8,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step142593 : Forces 13 101 11 [1,5,0,4,0,7,0,3,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step142594 : Forces 13 101 11 [1,5,10,4,0,7,0,3,0,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step142595 : Forces 13 101 11 [1,5,0,4,10,7,0,3,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step142596 : Forces 13 101 11 [1,5,0,4,0,7,10,3,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step142597 : Forces 13 101 11 [1,5,0,4,0,7,0,3,10,8,9,2] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step81788 : Forces 13 101 10 [1,5,0,4,0,7,0,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step142593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142594⟩, True.intro⟩, step142595⟩, True.intro⟩, step142596⟩, True.intro⟩, step142597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39136 : Forces 13 101 9 [1,5,0,4,0,7,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step81783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81784⟩, True.intro⟩, step81785⟩, True.intro⟩, step81786⟩, True.intro⟩, step81787⟩, True.intro⟩, step81788⟩, True.intro⟩
  decide +kernel

theorem step81789 : Forces 13 101 10 [1,5,0,4,0,7,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81790 : Forces 13 101 10 [1,5,9,4,0,7,0,3,0,0,8,2] [] Required := by
  refine priced 10002 [(417,p 0x1964c4a0992730f18a40c51852882942),(2083,p 0x3299294111ce61a2948),(833,p 0x4c94a039ce)] ?_
  decide +kernel

theorem step81791 : Forces 13 101 10 [1,5,0,4,9,7,0,3,0,0,8,2] [] Required := by
  refine priced 10004 [(122,p 0x1964c4a0c94730939449c834618830c2),(610,p 0x1964c4a0a92730839441c834618830c2),(122,p 0x1964c4a0a92730839441c834518828c2),(1097,p 0x5294)] ?_
  decide +kernel

theorem step220670 : Forces 13 101 12 [1,5,0,4,0,7,9,3,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step220671 : Forces 13 101 12 [1,5,11,4,0,7,9,3,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step220672 : Forces 13 101 12 [1,5,0,4,11,7,9,3,0,0,8,2] [] Required := by
  refine priced 9999 [(278,p 0xcb2625031271493094944a4844818840c2),(555,p 0x32c98940949c4a4c2c518828c2),(1389,p 0x5294)] ?_
  decide +kernel

theorem step220673 : Forces 13 101 12 [1,5,0,4,0,7,9,3,11,0,8,2] [] Required := by
  refine priced 10006 [(273,p 0xc98a48c520628e294626494834618830c2),(182,p 0xc98a48c520628e294626414834518828c2),(818,p 0x32529229481a314824418820c2)] ?_
  decide +kernel

theorem step220674 : Forces 13 101 12 [1,5,0,4,0,7,9,3,0,11,8,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step142598 : Forces 13 101 11 [1,5,0,4,0,7,9,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step220670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220671⟩, True.intro⟩, step220672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220673⟩, step220674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81792 : Forces 13 101 10 [1,5,0,4,0,7,9,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step142598
  decide +kernel

theorem step220675 : Forces 13 101 12 [1,5,0,4,0,7,0,3,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220676 : Forces 13 101 12 [1,5,11,4,0,7,0,3,9,0,8,2] [] Required := by
  refine priced 25 [(1,p 0xc98a48c520a9273111ca40c51862883142),(3,p 0x19294914a41320e61a3148)] ?_
  decide +kernel

theorem step220677 : Forces 13 101 12 [1,5,0,4,11,7,0,3,9,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step220678 : Forces 13 101 12 [1,5,0,4,0,7,11,3,9,0,8,2] [] Required := by
  refine priced 10006 [(273,p 0xc98a48c520628e294626494834618830c2),(182,p 0xc98a48c520628e294626414834518828c2),(818,p 0x32529229481a314824418820c2)] ?_
  decide +kernel

theorem step220679 : Forces 13 101 12 [1,5,0,4,0,7,0,3,9,11,8,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622394834518828c2),(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step142599 : Forces 13 101 11 [1,5,0,4,0,7,0,3,9,0,8,2] [] Required := by
  refine splitGap ?_ step220675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220676⟩, True.intro⟩, step220677⟩, True.intro⟩, step220678⟩, True.intro⟩, True.intro⟩, step220679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81793 : Forces 13 101 10 [1,5,0,4,0,7,0,3,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step142599
  decide +kernel

theorem step220680 : Forces 13 101 12 [1,5,0,4,0,7,0,3,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220681 : Forces 13 101 12 [1,5,11,4,0,7,0,3,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step220682 : Forces 13 101 12 [1,5,0,4,11,7,0,3,0,9,8,2] [] Required := by
  refine priced 10006 [(313,p 0x64c4a0a92730839441c834618830c2),(312,p 0x64c4a0a92730839441c834518828c2),(313,p 0x64c4a0992730839441c834518828c2)] ?_
  decide +kernel

theorem step313958 : Forces 13 101 13 [1,5,0,4,0,7,11,3,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step313959 : Forces 13 101 13 [1,5,12,4,0,7,11,3,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step313960 : Forces 13 101 13 [1,5,0,4,12,7,11,3,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step313961 : Forces 13 101 13 [1,5,0,4,0,7,11,3,12,9,8,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step220683 : Forces 13 101 12 [1,5,0,4,0,7,11,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step313958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313959⟩, True.intro⟩, step313960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220684 : Forces 13 101 12 [1,5,0,4,0,7,0,3,11,9,8,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622394834518828c2),(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step142600 : Forces 13 101 11 [1,5,0,4,0,7,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step220680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220681⟩, True.intro⟩, step220682⟩, True.intro⟩, step220683⟩, True.intro⟩, step220684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81794 : Forces 13 101 10 [1,5,0,4,0,7,0,3,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step142600
  decide +kernel

theorem step39137 : Forces 13 101 9 [1,5,0,4,0,7,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step81789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81790⟩, True.intro⟩, step81791⟩, True.intro⟩, step81792⟩, True.intro⟩, step81793⟩, step81794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17575 : Forces 13 101 8 [1,5,0,4,0,7,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step39131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39132⟩, True.intro⟩, step39133⟩, True.intro⟩, step39134⟩, True.intro⟩, step39135⟩, step39136⟩, step39137⟩, True.intro⟩
  decide +kernel

theorem step39138 : Forces 13 101 9 [1,5,0,4,0,0,7,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step39139 : Forces 13 101 9 [1,5,8,4,0,0,7,3,0,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x1965529281493914452902946),(2,p 0x65525291a294a)] ?_
  decide +kernel

theorem step39140 : Forces 13 101 9 [1,5,0,4,8,0,7,3,0,0,0,2] [] Required := by
  refine priced 10001 [(741,p 0x65964c4a0524e4c831441882c518828c2),(370,p 0x65954a4a04a4e44831431882c518828c2),(741,p 0x325294)] ?_
  decide +kernel

theorem step81795 : Forces 13 101 10 [1,5,0,4,0,8,7,3,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step81796 : Forces 13 101 10 [1,5,9,4,0,8,7,3,0,0,0,2] [] Required := by
  refine collision 1 4 5 8 18 ?_
  decide +kernel

theorem step81797 : Forces 13 101 10 [1,5,0,4,9,8,7,3,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c2c518828c2),(1,p 0x6596494a04a4e24418820c2),(1,p 0x32ca64a501c318818c2)] ?_
  decide +kernel

theorem step81798 : Forces 13 101 10 [1,5,0,4,0,8,7,3,9,0,0,2] [] Required := by
  refine priced 10001 [(357,p 0x32c98a48c520628e294626494834618830c2),(143,p 0x1964c524629029472239482c418820c2),(786,p 0xcb2529229481a314824418820c2),(1071,p 0x62d6)] ?_
  decide +kernel

theorem step81799 : Forces 13 101 10 [1,5,0,4,0,8,7,3,0,9,0,2] [] Required := by
  refine priced 9999 [(704,p 0x3262d464c4a0524e252622414834518828c2),(71,p 0x19316a2a525025271a314824418820c2),(352,p 0x19316a2a525025271a294824418820c2),(70,p 0xc98b51325281a294824418820c2),(2395,p 0x5ad6)] ?_
  decide +kernel

theorem step313962 : Forces 13 101 13 [1,5,0,4,0,8,7,3,0,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step313963 : Forces 13 101 13 [1,5,12,4,0,8,7,3,0,0,9,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step313964 : Forces 13 101 13 [1,5,0,4,12,8,7,3,0,0,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x32a94940949c4a4c24418820c2),(1666,p 0x5294)] ?_
  decide +kernel

theorem step313965 : Forces 13 101 13 [1,5,0,4,0,8,7,3,12,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step384541 : Forces 13 101 14 [1,5,0,4,0,8,7,3,0,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step384542 : Forces 13 101 14 [1,5,13,4,0,8,7,3,0,12,9,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step384543 : Forces 13 101 14 [1,5,0,4,13,8,7,3,0,12,9,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step384544 : Forces 13 101 14 [1,5,0,4,0,8,7,3,13,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step313966 : Forces 13 101 13 [1,5,0,4,0,8,7,3,0,12,9,2] [] Required := by
  refine splitGap ?_ step384541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384542⟩, True.intro⟩, step384543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220685 : Forces 13 101 12 [1,5,0,4,0,8,7,3,0,0,9,2] [] Required := by
  refine splitGap ?_ step313962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313963⟩, True.intro⟩, step313964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313965⟩, step313966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142601 : Forces 13 101 11 [1,5,0,4,0,8,7,3,0,0,9,2] [] Required := by
  refine advance 10 12 ?_ step220685
  decide +kernel

theorem step81800 : Forces 13 101 10 [1,5,0,4,0,8,7,3,0,0,9,2] [] Required := by
  refine advance 6 8 ?_ step142601
  decide +kernel

theorem step39141 : Forces 13 101 9 [1,5,0,4,0,8,7,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step81795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81796⟩, True.intro⟩, step81797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81798⟩, step81799⟩, step81800⟩, True.intro⟩
  decide +kernel

theorem step39142 : Forces 13 101 9 [1,5,0,4,0,0,7,3,8,0,0,2] [] Required := by
  refine priced 25 [(1,p 0x659314918a40c51caa6414834518828c2),(1,p 0x659314914a40a51c9a239482c518828c2),(1,p 0x1964a524896294824418820c2)] ?_
  decide +kernel

theorem step81801 : Forces 13 101 10 [1,5,0,4,0,0,7,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step81802 : Forces 13 101 10 [1,5,9,4,0,0,7,3,0,8,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d454a4a0524e4511ca40a51852882942),(1429,p 0x64c5a8a92940949c8962948)] ?_
  decide +kernel

theorem step81803 : Forces 13 101 10 [1,5,0,4,9,0,7,3,0,8,0,2] [] Required := by
  refine priced 10001 [(741,p 0x3262d464c4a0524e4c831441882c518828c2),(370,p 0x3262d454a4a04a4e44831431882c518828c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step81804 : Forces 13 101 10 [1,5,0,4,0,9,7,3,0,8,0,2] [] Required := by
  refine priced 9999 [(704,p 0x3262d464c4a0524e252622414834518828c2),(71,p 0x19316a2a525025271a314824418820c2),(352,p 0x19316a2a525025271a294824418820c2),(70,p 0xc98b51325281a294824418820c2),(2395,p 0x5ad6)] ?_
  decide +kernel

theorem step81805 : Forces 13 101 10 [1,5,0,4,0,0,7,3,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step313967 : Forces 13 101 13 [1,5,0,4,0,0,7,3,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step313968 : Forces 13 101 13 [1,5,12,4,0,0,7,3,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step384545 : Forces 13 101 14 [1,5,0,4,12,0,7,3,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384546 : Forces 13 101 14 [1,5,13,4,12,0,7,3,0,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step422321 : Forces 13 101 15 [1,5,0,4,12,13,7,3,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step422322 : Forces 13 101 15 [1,5,14,4,12,13,7,3,0,8,9,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step422323 : Forces 13 101 15 [1,5,0,4,12,13,7,3,14,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step384547 : Forces 13 101 14 [1,5,0,4,12,13,7,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step422321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384548 : Forces 13 101 14 [1,5,0,4,12,0,7,3,13,8,9,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step313969 : Forces 13 101 13 [1,5,0,4,12,0,7,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step384545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384546⟩, True.intro⟩, True.intro⟩, step384547⟩, True.intro⟩, True.intro⟩, step384548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313970 : Forces 13 101 13 [1,5,0,4,0,12,7,3,0,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step313971 : Forces 13 101 13 [1,5,0,4,0,0,7,3,12,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step220686 : Forces 13 101 12 [1,5,0,4,0,0,7,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step313967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313968⟩, True.intro⟩, step313969⟩, step313970⟩, True.intro⟩, True.intro⟩, step313971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142602 : Forces 13 101 11 [1,5,0,4,0,0,7,3,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step220686
  decide +kernel

theorem step81806 : Forces 13 101 10 [1,5,0,4,0,0,7,3,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step142602
  decide +kernel

theorem step39143 : Forces 13 101 9 [1,5,0,4,0,0,7,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step81801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81802⟩, True.intro⟩, step81803⟩, step81804⟩, True.intro⟩, True.intro⟩, step81805⟩, True.intro⟩, step81806⟩, True.intro⟩
  decide +kernel

theorem step39144 : Forces 13 101 9 [1,5,0,4,0,0,7,3,0,0,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17576 : Forces 13 101 8 [1,5,0,4,0,0,7,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step39138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39139⟩, True.intro⟩, step39140⟩, step39141⟩, True.intro⟩, True.intro⟩, step39142⟩, step39143⟩, step39144⟩, True.intro⟩
  decide +kernel

theorem step17577 : Forces 13 101 8 [1,5,0,4,0,0,0,3,7,0,0,2] [] Required := by
  refine priced 10001 [(741,p 0xcb2629231482a9a2394834518828c2),(370,p 0xcb2629229482699a31482c418820c2),(370,p 0x316b1e318c)] ?_
  decide +kernel

theorem step39145 : Forces 13 101 9 [1,5,0,4,0,0,0,3,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step39146 : Forces 13 101 9 [1,5,8,4,0,0,0,3,0,7,0,2] [] Required := by
  refine priced 10001 [(893,p 0x64c5a8a94941344d18a40a51852882942),(536,p 0xc98b51529282689a2948),(357,p 0xc98b51529282279a2948),(178,p 0xc98b51325282279a2948),(179,p 0x3262d44c94a089e294a),(357,p 0x3262d44c94a089a294a)] ?_
  decide +kernel

theorem step39147 : Forces 13 101 9 [1,5,0,4,8,0,0,3,0,7,0,2] [] Required := by
  refine priced 61 [(2,p 0x64c5a8c9894154c8314418834618830c2),(1,p 0x64c5a8c989415448314418834518828c2),(2,p 0x64c5a8c98941544831439882c518828c2),(1,p 0x64c5a8c96941544831439882c518828c2),(1,p 0x316b22318c)] ?_
  decide +kernel

theorem step81807 : Forces 13 101 10 [1,5,0,4,0,8,0,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81808 : Forces 13 101 10 [1,5,9,4,0,8,0,3,0,7,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step81809 : Forces 13 101 10 [1,5,0,4,9,8,0,3,0,7,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step142603 : Forces 13 101 11 [1,5,0,4,0,8,9,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step142604 : Forces 13 101 11 [1,5,10,4,0,8,9,3,0,7,0,2] [] Required := by
  refine collision 0 4 5 8 20 ?_
  decide +kernel

theorem step142605 : Forces 13 101 11 [1,5,0,4,10,8,9,3,0,7,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step142606 : Forces 13 101 11 [1,5,0,4,0,8,9,3,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step142607 : Forces 13 101 11 [1,5,0,4,0,8,9,3,0,7,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step81810 : Forces 13 101 10 [1,5,0,4,0,8,9,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step142603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142604⟩, True.intro⟩, step142605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142606⟩, True.intro⟩, step142607⟩, True.intro⟩
  decide +kernel

theorem step81811 : Forces 13 101 10 [1,5,0,4,0,8,0,3,9,7,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step142608 : Forces 13 101 11 [1,5,0,4,0,8,0,3,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step142609 : Forces 13 101 11 [1,5,10,4,0,8,0,3,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step142610 : Forces 13 101 11 [1,5,0,4,10,8,0,3,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step142611 : Forces 13 101 11 [1,5,0,4,0,8,10,3,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step142612 : Forces 13 101 11 [1,5,0,4,0,8,0,3,10,7,9,2] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step81812 : Forces 13 101 10 [1,5,0,4,0,8,0,3,0,7,9,2] [] Required := by
  refine splitGap ?_ step142608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142609⟩, True.intro⟩, step142610⟩, True.intro⟩, step142611⟩, True.intro⟩, step142612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39148 : Forces 13 101 9 [1,5,0,4,0,8,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step81807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81808⟩, True.intro⟩, step81809⟩, True.intro⟩, step81810⟩, True.intro⟩, step81811⟩, True.intro⟩, step81812⟩, True.intro⟩
  decide +kernel

theorem step81813 : Forces 13 101 10 [1,5,0,4,0,0,8,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step81814 : Forces 13 101 10 [1,5,9,4,0,0,8,3,0,7,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d454a4a0524e4511ca40a51852882942),(1429,p 0x64c5a8a92940949c8962948)] ?_
  decide +kernel

theorem step81815 : Forces 13 101 10 [1,5,0,4,9,0,8,3,0,7,0,2] [] Required := by
  refine priced 10001 [(741,p 0x3262d464c4a0524e4c831441882c518828c2),(370,p 0x3262d454a4a04a4e44831431882c518828c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step142613 : Forces 13 101 11 [1,5,0,4,0,9,8,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step142614 : Forces 13 101 11 [1,5,10,4,0,9,8,3,0,7,0,2] [] Required := by
  refine collision 0 4 5 8 20 ?_
  decide +kernel

theorem step142615 : Forces 13 101 11 [1,5,0,4,10,9,8,3,0,7,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step142616 : Forces 13 101 11 [1,5,0,4,0,9,8,3,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step142617 : Forces 13 101 11 [1,5,0,4,0,9,8,3,0,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step81816 : Forces 13 101 10 [1,5,0,4,0,9,8,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step142613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142614⟩, True.intro⟩, step142615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142616⟩, True.intro⟩, step142617⟩, True.intro⟩
  decide +kernel

theorem step81817 : Forces 13 101 10 [1,5,0,4,0,0,8,3,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step81818 : Forces 13 101 10 [1,5,0,4,0,0,8,3,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step39149 : Forces 13 101 9 [1,5,0,4,0,0,8,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step81813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81814⟩, True.intro⟩, step81815⟩, step81816⟩, True.intro⟩, True.intro⟩, step81817⟩, True.intro⟩, step81818⟩, True.intro⟩
  decide +kernel

theorem step39150 : Forces 13 101 9 [1,5,0,4,0,0,0,3,8,7,0,2] [] Required := by
  refine priced 10002 [(91,p 0x64c5a862d2316832aa641482c518828c2),(545,p 0x64c5a862d23168269a239482c518828c2),(91,p 0x64c5a862d23168269a239482c418820c2),(182,p 0x64c5a862d231682689e31482c418820c2),(182,p 0x64c5a862d231682689a31482c418820c2),(182,p 0x3262d431692689a314824418820c2)] ?_
  decide +kernel

theorem step81819 : Forces 13 101 10 [1,5,0,4,0,0,0,3,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step81820 : Forces 13 101 10 [1,5,9,4,0,0,0,3,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step81821 : Forces 13 101 10 [1,5,0,4,9,0,0,3,0,7,8,2] [] Required := by
  refine priced 10 [(1,p 0xc989415448314418834518828c2)] ?_
  decide +kernel

theorem step220687 : Forces 13 101 12 [1,5,0,4,0,9,0,3,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220688 : Forces 13 101 12 [1,5,11,4,0,9,0,3,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step220689 : Forces 13 101 12 [1,5,0,4,11,9,0,3,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step313972 : Forces 13 101 13 [1,5,0,4,0,9,11,3,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step313973 : Forces 13 101 13 [1,5,12,4,0,9,11,3,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step384549 : Forces 13 101 14 [1,5,0,4,12,9,11,3,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step384550 : Forces 13 101 14 [1,5,13,4,12,9,11,3,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step384551 : Forces 13 101 14 [1,5,0,4,12,9,11,3,13,7,8,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step313974 : Forces 13 101 13 [1,5,0,4,12,9,11,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step384549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313975 : Forces 13 101 13 [1,5,0,4,0,9,11,3,12,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220690 : Forces 13 101 12 [1,5,0,4,0,9,11,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step313972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313973⟩, True.intro⟩, step313974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220691 : Forces 13 101 12 [1,5,0,4,0,9,0,3,11,7,8,2] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step142618 : Forces 13 101 11 [1,5,0,4,0,9,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step220687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220688⟩, True.intro⟩, step220689⟩, True.intro⟩, step220690⟩, True.intro⟩, step220691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81822 : Forces 13 101 10 [1,5,0,4,0,9,0,3,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step142618
  decide +kernel

theorem step220692 : Forces 13 101 12 [1,5,0,4,0,0,9,3,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step220693 : Forces 13 101 12 [1,5,11,4,0,0,9,3,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step220694 : Forces 13 101 12 [1,5,0,4,11,0,9,3,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step384552 : Forces 13 101 14 [1,5,0,4,0,11,9,3,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step384553 : Forces 13 101 14 [1,5,13,4,0,11,9,3,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step384554 : Forces 13 101 14 [1,5,0,4,13,11,9,3,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step384555 : Forces 13 101 14 [1,5,0,4,0,11,9,3,13,7,8,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step313976 : Forces 13 101 13 [1,5,0,4,0,11,9,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step384552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384553⟩, True.intro⟩, step384554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220695 : Forces 13 101 12 [1,5,0,4,0,11,9,3,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step313976
  decide +kernel

theorem step220696 : Forces 13 101 12 [1,5,0,4,0,0,9,3,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step142619 : Forces 13 101 11 [1,5,0,4,0,0,9,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step220692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220693⟩, True.intro⟩, step220694⟩, step220695⟩, True.intro⟩, True.intro⟩, step220696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81823 : Forces 13 101 10 [1,5,0,4,0,0,9,3,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step142619
  decide +kernel

theorem step81824 : Forces 13 101 10 [1,5,0,4,0,0,0,3,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step39151 : Forces 13 101 9 [1,5,0,4,0,0,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step81819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81820⟩, True.intro⟩, step81821⟩, step81822⟩, step81823⟩, True.intro⟩, step81824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17578 : Forces 13 101 8 [1,5,0,4,0,0,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step39145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39146⟩, True.intro⟩, step39147⟩, step39148⟩, step39149⟩, True.intro⟩, step39150⟩, True.intro⟩, step39151⟩, True.intro⟩
  decide +kernel

end Pure13L101
