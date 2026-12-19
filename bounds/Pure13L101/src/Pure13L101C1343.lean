import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38729 : Forces 13 101 9 [1,4,0,6,7,0,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831439882c518828c2),(1,p 0xcb2c929413447314318824418820c2),(1,p 0x6594c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step38730 : Forces 13 101 9 [1,4,8,6,7,0,0,3,0,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step38731 : Forces 13 101 9 [1,4,0,6,7,8,0,3,0,0,0,2] [] Required := by
  refine priced 9997 [(294,p 0x65964c4a0a92730939441c834618830c2),(294,p 0x65964c4a0a92730839441c834618830c2),(294,p 0x65964c4a0a92730839441c834518828c2),(1177,p 0x2e5294)] ?_
  decide +kernel

theorem step38732 : Forces 13 101 9 [1,4,0,6,7,0,8,3,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x65964c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step38733 : Forces 13 101 9 [1,4,0,6,7,0,0,3,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step38734 : Forces 13 101 9 [1,4,0,6,7,0,0,3,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c989415448314418834518828c2)] ?_
  decide +kernel

theorem step81156 : Forces 13 101 10 [1,4,0,6,7,0,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step81157 : Forces 13 101 10 [1,4,9,6,7,0,0,3,0,0,8,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step81158 : Forces 13 101 10 [1,4,0,6,7,9,0,3,0,0,8,2] [] Required := by
  refine priced 10004 [(122,p 0x1964c4a0c94730939449c834618830c2),(610,p 0x1964c4a0a92730839441c834618830c2),(122,p 0x1964c4a0a92730839441c834518828c2),(1097,p 0x5294)] ?_
  decide +kernel

theorem step219669 : Forces 13 101 12 [1,4,0,6,7,0,9,3,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step219670 : Forces 13 101 12 [1,4,11,6,7,0,9,3,0,0,8,2] [] Required := by
  refine priced 10001 [(1429,p 0xcaa4a50252722398a),(1428,p 0x32992940949c398c)] ?_
  decide +kernel

theorem step219671 : Forces 13 101 12 [1,4,0,6,7,11,9,3,0,0,8,2] [] Required := by
  refine priced 9997 [(476,p 0x32c98940a49c4a4c34618830c2),(476,p 0x32c98940949c4a4c2c518828c2),(953,p 0x5294)] ?_
  decide +kernel

theorem step219672 : Forces 13 101 12 [1,4,0,6,7,0,9,3,11,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831441882c518828c2),(555,p 0xc98a48a520528e44831439882c518828c2)] ?_
  decide +kernel

theorem step421786 : Forces 13 101 15 [1,4,0,6,7,0,9,3,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step421787 : Forces 13 101 15 [1,4,14,6,7,0,9,3,0,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step421788 : Forces 13 101 15 [1,4,0,6,7,14,9,3,0,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step421789 : Forces 13 101 15 [1,4,0,6,7,0,9,3,14,11,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831441882c518828c2)] ?_
  decide +kernel

theorem step383596 : Forces 13 101 14 [1,4,0,6,7,0,9,3,0,11,8,2] [] Required := by
  refine splitGap ?_ step421786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421787⟩, True.intro⟩, True.intro⟩, step421788⟩, True.intro⟩, True.intro⟩, step421789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312847 : Forces 13 101 13 [1,4,0,6,7,0,9,3,0,11,8,2] [] Required := by
  refine advance 3 5 ?_ step383596
  decide +kernel

theorem step219673 : Forces 13 101 12 [1,4,0,6,7,0,9,3,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step312847
  decide +kernel

theorem step141786 : Forces 13 101 11 [1,4,0,6,7,0,9,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step219669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219670⟩, True.intro⟩, True.intro⟩, step219671⟩, True.intro⟩, True.intro⟩, step219672⟩, step219673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81159 : Forces 13 101 10 [1,4,0,6,7,0,9,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141786
  decide +kernel

theorem step81160 : Forces 13 101 10 [1,4,0,6,7,0,0,3,9,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step219674 : Forces 13 101 12 [1,4,0,6,7,0,0,3,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step219675 : Forces 13 101 12 [1,4,11,6,7,0,0,3,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step312848 : Forces 13 101 13 [1,4,0,6,7,11,0,3,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step312849 : Forces 13 101 13 [1,4,12,6,7,11,0,3,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step421790 : Forces 13 101 15 [1,4,0,6,7,11,12,3,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421791 : Forces 13 101 15 [1,4,14,6,7,11,12,3,0,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421792 : Forces 13 101 15 [1,4,0,6,7,11,12,3,14,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step383597 : Forces 13 101 14 [1,4,0,6,7,11,12,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step421790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312850 : Forces 13 101 13 [1,4,0,6,7,11,12,3,0,9,8,2] [] Required := by
  refine advance 3 5 ?_ step383597
  decide +kernel

theorem step312851 : Forces 13 101 13 [1,4,0,6,7,11,0,3,12,9,8,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step219676 : Forces 13 101 12 [1,4,0,6,7,11,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step312848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312850⟩, True.intro⟩, step312851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312852 : Forces 13 101 13 [1,4,0,6,7,0,11,3,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step312853 : Forces 13 101 13 [1,4,12,6,7,0,11,3,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step312854 : Forces 13 101 13 [1,4,0,6,7,12,11,3,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step312855 : Forces 13 101 13 [1,4,0,6,7,0,11,3,12,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831441882c518828c2)] ?_
  decide +kernel

theorem step219677 : Forces 13 101 12 [1,4,0,6,7,0,11,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step312852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312853⟩, True.intro⟩, True.intro⟩, step312854⟩, True.intro⟩, True.intro⟩, step312855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219678 : Forces 13 101 12 [1,4,0,6,7,0,0,3,11,9,8,2] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2)] ?_
  decide +kernel

theorem step141787 : Forces 13 101 11 [1,4,0,6,7,0,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step219674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219675⟩, True.intro⟩, True.intro⟩, step219676⟩, step219677⟩, True.intro⟩, step219678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81161 : Forces 13 101 10 [1,4,0,6,7,0,0,3,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step141787
  decide +kernel

theorem step38735 : Forces 13 101 9 [1,4,0,6,7,0,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step81156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81157⟩, True.intro⟩, True.intro⟩, step81158⟩, step81159⟩, True.intro⟩, step81160⟩, step81161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17412 : Forces 13 101 8 [1,4,0,6,7,0,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step38729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38730⟩, True.intro⟩, True.intro⟩, step38731⟩, step38732⟩, True.intro⟩, step38733⟩, step38734⟩, step38735⟩, True.intro⟩
  decide +kernel

theorem step38736 : Forces 13 101 9 [1,4,0,6,0,7,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step38737 : Forces 13 101 9 [1,4,8,6,0,7,0,3,0,0,0,2] [] Required := by
  refine priced 5 [(1,p 0x1965529282641cc3462902946)] ?_
  decide +kernel

theorem step38738 : Forces 13 101 9 [1,4,0,6,8,7,0,3,0,0,0,2] [] Required := by
  refine priced 9997 [(294,p 0x65964c4a0a92730939441c834618830c2),(294,p 0x65964c4a0a92730839441c834618830c2),(294,p 0x65964c4a0a92730839441c834518828c2),(1177,p 0x2e5294)] ?_
  decide +kernel

theorem step81162 : Forces 13 101 10 [1,4,0,6,0,7,8,3,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step81163 : Forces 13 101 10 [1,4,9,6,0,7,8,3,0,0,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step81164 : Forces 13 101 10 [1,4,0,6,9,7,8,3,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step81165 : Forces 13 101 10 [1,4,0,6,0,7,8,3,9,0,0,2] [] Required := by
  refine priced 10001 [(357,p 0x32c98a48c520628e294626494834618830c2),(143,p 0x1964c524629029472239482c418820c2),(786,p 0xcb2529229481a314824418820c2),(1071,p 0x62d6)] ?_
  decide +kernel

theorem step141788 : Forces 13 101 11 [1,4,0,6,0,7,8,3,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step141789 : Forces 13 101 11 [1,4,10,6,0,7,8,3,0,9,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step141790 : Forces 13 101 11 [1,4,0,6,10,7,8,3,0,9,0,2] [] Required := by
  refine priced 119 [(1,p 0xc98b519312818938a4984a4a44718838c2),(4,p 0x64c5a8c98940b49c4a4c34518828c2),(7,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step141791 : Forces 13 101 11 [1,4,0,6,0,7,8,3,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step383598 : Forces 13 101 14 [1,4,0,6,0,7,8,3,0,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step383599 : Forces 13 101 14 [1,4,13,6,0,7,8,3,0,9,10,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step383600 : Forces 13 101 14 [1,4,0,6,13,7,8,3,0,9,10,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step383601 : Forces 13 101 14 [1,4,0,6,0,7,8,3,13,9,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step312856 : Forces 13 101 13 [1,4,0,6,0,7,8,3,0,9,10,2] [] Required := by
  refine splitGap ?_ step383598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383599⟩, True.intro⟩, step383600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219679 : Forces 13 101 12 [1,4,0,6,0,7,8,3,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step312856
  decide +kernel

theorem step141792 : Forces 13 101 11 [1,4,0,6,0,7,8,3,0,9,10,2] [] Required := by
  refine advance 6 8 ?_ step219679
  decide +kernel

theorem step81166 : Forces 13 101 10 [1,4,0,6,0,7,8,3,0,9,0,2] [] Required := by
  refine splitGap ?_ step141788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141789⟩, True.intro⟩, step141790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141791⟩, True.intro⟩, step141792⟩, True.intro⟩
  decide +kernel

theorem step81167 : Forces 13 101 10 [1,4,0,6,0,7,8,3,0,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step38739 : Forces 13 101 9 [1,4,0,6,0,7,8,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step81162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81163⟩, True.intro⟩, step81164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81165⟩, step81166⟩, step81167⟩, True.intro⟩
  decide +kernel

theorem step81168 : Forces 13 101 10 [1,4,0,6,0,7,0,3,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81169 : Forces 13 101 10 [1,4,9,6,0,7,0,3,8,0,0,2] [] Required := by
  refine priced 5 [(1,p 0xcb2529229482641cc3462902946)] ?_
  decide +kernel

theorem step81170 : Forces 13 101 10 [1,4,0,6,9,7,0,3,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step81171 : Forces 13 101 10 [1,4,0,6,0,7,9,3,8,0,0,2] [] Required := by
  refine priced 10001 [(357,p 0x32c98a48c520628e294626494834618830c2),(143,p 0x1964c524629029472239482c418820c2),(786,p 0xcb2529229481a314824418820c2),(1071,p 0x62d6)] ?_
  decide +kernel

theorem step81172 : Forces 13 101 10 [1,4,0,6,0,7,0,3,8,9,0,2] [] Required := by
  refine priced 9999 [(53,p 0x3262d4316918b41930e62a494834518828c2),(692,p 0x3262d4316918b41324e62239482c518828c2),(372,p 0x3262d4316918b41324e61a31482c418820c2),(106,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step81173 : Forces 13 101 10 [1,4,0,6,0,7,0,3,8,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step38740 : Forces 13 101 9 [1,4,0,6,0,7,0,3,8,0,0,2] [] Required := by
  refine splitGap ?_ step81168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81169⟩, True.intro⟩, step81170⟩, True.intro⟩, step81171⟩, True.intro⟩, True.intro⟩, step81172⟩, step81173⟩, True.intro⟩
  decide +kernel

theorem step81174 : Forces 13 101 10 [1,4,0,6,0,7,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81175 : Forces 13 101 10 [1,4,9,6,0,7,0,3,0,8,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step81176 : Forces 13 101 10 [1,4,0,6,9,7,0,3,0,8,0,2] [] Required := by
  refine priced 9996 [(104,p 0x3262d464c4a0c98730a39449c834618830c2),(729,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step141793 : Forces 13 101 11 [1,4,0,6,0,7,9,3,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step141794 : Forces 13 101 11 [1,4,10,6,0,7,9,3,0,8,0,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step141795 : Forces 13 101 11 [1,4,0,6,10,7,9,3,0,8,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step141796 : Forces 13 101 11 [1,4,0,6,0,7,9,3,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step141797 : Forces 13 101 11 [1,4,0,6,0,7,9,3,0,8,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step81177 : Forces 13 101 10 [1,4,0,6,0,7,9,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step141793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141794⟩, True.intro⟩, step141795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141796⟩, True.intro⟩, step141797⟩, True.intro⟩
  decide +kernel

theorem step81178 : Forces 13 101 10 [1,4,0,6,0,7,0,3,9,8,0,2] [] Required := by
  refine priced 9999 [(53,p 0x3262d4316918b41930e62a494834518828c2),(692,p 0x3262d4316918b41324e62239482c518828c2),(372,p 0x3262d4316918b41324e61a31482c418820c2),(106,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step141798 : Forces 13 101 11 [1,4,0,6,0,7,0,3,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step141799 : Forces 13 101 11 [1,4,10,6,0,7,0,3,0,8,9,2] [] Required := by
  refine priced 10001 [(1429,p 0xb94941120e61a3148),(1428,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step141800 : Forces 13 101 11 [1,4,0,6,10,7,0,3,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step141801 : Forces 13 101 11 [1,4,0,6,0,7,10,3,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step141802 : Forces 13 101 11 [1,4,0,6,0,7,0,3,10,8,9,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step81179 : Forces 13 101 10 [1,4,0,6,0,7,0,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step141798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141799⟩, True.intro⟩, step141800⟩, True.intro⟩, step141801⟩, True.intro⟩, step141802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38741 : Forces 13 101 9 [1,4,0,6,0,7,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step81174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81175⟩, True.intro⟩, step81176⟩, True.intro⟩, step81177⟩, True.intro⟩, step81178⟩, True.intro⟩, step81179⟩, True.intro⟩
  decide +kernel

theorem step81180 : Forces 13 101 10 [1,4,0,6,0,7,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81181 : Forces 13 101 10 [1,4,9,6,0,7,0,3,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step81182 : Forces 13 101 10 [1,4,0,6,9,7,0,3,0,0,8,2] [] Required := by
  refine priced 10004 [(122,p 0x1964c4a0c94730939449c834618830c2),(610,p 0x1964c4a0a92730839441c834618830c2),(122,p 0x1964c4a0a92730839441c834518828c2),(1097,p 0x5294)] ?_
  decide +kernel

theorem step219680 : Forces 13 101 12 [1,4,0,6,0,7,9,3,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step219681 : Forces 13 101 12 [1,4,11,6,0,7,9,3,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step383602 : Forces 13 101 14 [1,4,0,6,11,7,9,3,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step383603 : Forces 13 101 14 [1,4,13,6,11,7,9,3,0,0,8,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step383604 : Forces 13 101 14 [1,4,0,6,11,7,9,3,13,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step421793 : Forces 13 101 15 [1,4,0,6,11,7,9,3,0,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421794 : Forces 13 101 15 [1,4,14,6,11,7,9,3,0,13,8,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step421795 : Forces 13 101 15 [1,4,0,6,11,7,9,3,14,13,8,2] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step383605 : Forces 13 101 14 [1,4,0,6,11,7,9,3,0,13,8,2] [] Required := by
  refine splitGap ?_ step421793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312857 : Forces 13 101 13 [1,4,0,6,11,7,9,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step383602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383604⟩, step383605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219682 : Forces 13 101 12 [1,4,0,6,11,7,9,3,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step312857
  decide +kernel

theorem step383606 : Forces 13 101 14 [1,4,0,6,0,7,9,3,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step383607 : Forces 13 101 14 [1,4,13,6,0,7,9,3,11,0,8,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step383608 : Forces 13 101 14 [1,4,0,6,13,7,9,3,11,0,8,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step383609 : Forces 13 101 14 [1,4,0,6,0,7,9,3,11,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step312858 : Forces 13 101 13 [1,4,0,6,0,7,9,3,11,0,8,2] [] Required := by
  refine splitGap ?_ step383606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383607⟩, True.intro⟩, step383608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219683 : Forces 13 101 12 [1,4,0,6,0,7,9,3,11,0,8,2] [] Required := by
  refine advance 6 8 ?_ step312858
  decide +kernel

theorem step219684 : Forces 13 101 12 [1,4,0,6,0,7,9,3,0,11,8,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step141803 : Forces 13 101 11 [1,4,0,6,0,7,9,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step219680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219681⟩, True.intro⟩, step219682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219683⟩, step219684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81183 : Forces 13 101 10 [1,4,0,6,0,7,9,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141803
  decide +kernel

theorem step219685 : Forces 13 101 12 [1,4,0,6,0,7,0,3,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step383610 : Forces 13 101 14 [1,4,11,6,0,7,0,3,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step383611 : Forces 13 101 14 [1,4,11,6,13,7,0,3,9,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step383612 : Forces 13 101 14 [1,4,11,6,0,7,13,3,9,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step383613 : Forces 13 101 14 [1,4,11,6,0,7,0,3,9,13,8,2] [] Required := by
  refine collision 1 4 9 11 21 ?_
  decide +kernel

theorem step312859 : Forces 13 101 13 [1,4,11,6,0,7,0,3,9,0,8,2] [] Required := by
  refine splitGap ?_ step383610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383611⟩, True.intro⟩, step383612⟩, True.intro⟩, True.intro⟩, step383613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219686 : Forces 13 101 12 [1,4,11,6,0,7,0,3,9,0,8,2] [] Required := by
  refine advance 7 9 ?_ step312859
  decide +kernel

theorem step383614 : Forces 13 101 14 [1,4,0,6,11,7,0,3,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step383615 : Forces 13 101 14 [1,4,13,6,11,7,0,3,9,0,8,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step383616 : Forces 13 101 14 [1,4,0,6,11,7,13,3,9,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step421796 : Forces 13 101 15 [1,4,0,6,11,7,0,3,9,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step421797 : Forces 13 101 15 [1,4,14,6,11,7,0,3,9,13,8,2] [] Required := by
  refine collision 1 5 7 12 35 ?_
  decide +kernel

theorem step421798 : Forces 13 101 15 [1,4,0,6,11,7,14,3,9,13,8,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step383617 : Forces 13 101 14 [1,4,0,6,11,7,0,3,9,13,8,2] [] Required := by
  refine splitGap ?_ step421796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312860 : Forces 13 101 13 [1,4,0,6,11,7,0,3,9,0,8,2] [] Required := by
  refine splitGap ?_ step383614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383616⟩, True.intro⟩, True.intro⟩, step383617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219687 : Forces 13 101 12 [1,4,0,6,11,7,0,3,9,0,8,2] [] Required := by
  refine advance 7 9 ?_ step312860
  decide +kernel

theorem step383618 : Forces 13 101 14 [1,4,0,6,0,7,11,3,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step383619 : Forces 13 101 14 [1,4,13,6,0,7,11,3,9,0,8,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step383620 : Forces 13 101 14 [1,4,0,6,13,7,11,3,9,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step383621 : Forces 13 101 14 [1,4,0,6,0,7,11,3,9,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step312861 : Forces 13 101 13 [1,4,0,6,0,7,11,3,9,0,8,2] [] Required := by
  refine splitGap ?_ step383618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383619⟩, True.intro⟩, step383620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219688 : Forces 13 101 12 [1,4,0,6,0,7,11,3,9,0,8,2] [] Required := by
  refine advance 7 9 ?_ step312861
  decide +kernel

theorem step219689 : Forces 13 101 12 [1,4,0,6,0,7,0,3,9,11,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step141804 : Forces 13 101 11 [1,4,0,6,0,7,0,3,9,0,8,2] [] Required := by
  refine splitGap ?_ step219685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219686⟩, True.intro⟩, step219687⟩, True.intro⟩, step219688⟩, True.intro⟩, True.intro⟩, step219689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81184 : Forces 13 101 10 [1,4,0,6,0,7,0,3,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141804
  decide +kernel

theorem step219690 : Forces 13 101 12 [1,4,0,6,0,7,0,3,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step219691 : Forces 13 101 12 [1,4,11,6,0,7,0,3,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step219692 : Forces 13 101 12 [1,4,0,6,11,7,0,3,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step312862 : Forces 13 101 13 [1,4,0,6,0,7,11,3,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step312863 : Forces 13 101 13 [1,4,12,6,0,7,11,3,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step312864 : Forces 13 101 13 [1,4,0,6,12,7,11,3,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step312865 : Forces 13 101 13 [1,4,0,6,0,7,11,3,12,9,8,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step219693 : Forces 13 101 12 [1,4,0,6,0,7,11,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step312862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312863⟩, True.intro⟩, step312864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312866 : Forces 13 101 13 [1,4,0,6,0,7,0,3,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step312867 : Forces 13 101 13 [1,4,12,6,0,7,0,3,11,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step312868 : Forces 13 101 13 [1,4,0,6,12,7,0,3,11,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step312869 : Forces 13 101 13 [1,4,0,6,0,7,12,3,11,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step219694 : Forces 13 101 12 [1,4,0,6,0,7,0,3,11,9,8,2] [] Required := by
  refine splitGap ?_ step312866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312867⟩, True.intro⟩, step312868⟩, True.intro⟩, step312869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141805 : Forces 13 101 11 [1,4,0,6,0,7,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step219690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219691⟩, True.intro⟩, step219692⟩, True.intro⟩, step219693⟩, True.intro⟩, step219694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81185 : Forces 13 101 10 [1,4,0,6,0,7,0,3,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step141805
  decide +kernel

theorem step38742 : Forces 13 101 9 [1,4,0,6,0,7,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step81180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81181⟩, True.intro⟩, step81182⟩, True.intro⟩, step81183⟩, True.intro⟩, step81184⟩, step81185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17413 : Forces 13 101 8 [1,4,0,6,0,7,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step38736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38737⟩, True.intro⟩, step38738⟩, True.intro⟩, step38739⟩, True.intro⟩, step38740⟩, step38741⟩, step38742⟩, True.intro⟩
  decide +kernel

theorem step38743 : Forces 13 101 9 [1,4,0,6,0,0,7,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step38744 : Forces 13 101 9 [1,4,8,6,0,0,7,3,0,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x1965529281493914452902946),(2,p 0x65525291a294a)] ?_
  decide +kernel

theorem step38745 : Forces 13 101 9 [1,4,0,6,8,0,7,3,0,0,0,2] [] Required := by
  refine priced 10001 [(741,p 0x65964c4a0524e4c831441882c518828c2),(370,p 0x65954a4a04a4e44831431882c518828c2),(741,p 0x325294)] ?_
  decide +kernel

theorem step81186 : Forces 13 101 10 [1,4,0,6,0,8,7,3,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step81187 : Forces 13 101 10 [1,4,9,6,0,8,7,3,0,0,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step81188 : Forces 13 101 10 [1,4,0,6,9,8,7,3,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step81189 : Forces 13 101 10 [1,4,0,6,0,8,7,3,9,0,0,2] [] Required := by
  refine priced 10001 [(357,p 0x32c98a48c520628e294626494834618830c2),(143,p 0x1964c524629029472239482c418820c2),(786,p 0xcb2529229481a314824418820c2),(1071,p 0x62d6)] ?_
  decide +kernel

theorem step219695 : Forces 13 101 12 [1,4,0,6,0,8,7,3,0,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step219696 : Forces 13 101 12 [1,4,11,6,0,8,7,3,0,9,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step219697 : Forces 13 101 12 [1,4,0,6,11,8,7,3,0,9,0,2] [] Required := by
  refine priced 10000 [(889,p 0x64c5a8c96940a49c4a4c2c518828c2),(222,p 0x3262d454a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step219698 : Forces 13 101 12 [1,4,0,6,0,8,7,3,11,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step312870 : Forces 13 101 13 [1,4,0,6,0,8,7,3,0,9,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step312871 : Forces 13 101 13 [1,4,12,6,0,8,7,3,0,9,11,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step312872 : Forces 13 101 13 [1,4,0,6,12,8,7,3,0,9,11,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step312873 : Forces 13 101 13 [1,4,0,6,0,8,7,3,12,9,11,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step219699 : Forces 13 101 12 [1,4,0,6,0,8,7,3,0,9,11,2] [] Required := by
  refine splitGap ?_ step312870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312871⟩, True.intro⟩, step312872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141806 : Forces 13 101 11 [1,4,0,6,0,8,7,3,0,9,0,2] [] Required := by
  refine splitGap ?_ step219695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219696⟩, True.intro⟩, step219697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219698⟩, True.intro⟩, step219699⟩, True.intro⟩
  decide +kernel

theorem step81190 : Forces 13 101 10 [1,4,0,6,0,8,7,3,0,9,0,2] [] Required := by
  refine advance 6 8 ?_ step141806
  decide +kernel

theorem step312874 : Forces 13 101 13 [1,4,0,6,0,8,7,3,0,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step312875 : Forces 13 101 13 [1,4,12,6,0,8,7,3,0,0,9,2] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step312876 : Forces 13 101 13 [1,4,0,6,12,8,7,3,0,0,9,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step312877 : Forces 13 101 13 [1,4,0,6,0,8,7,3,12,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step383622 : Forces 13 101 14 [1,4,0,6,0,8,7,3,0,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step383623 : Forces 13 101 14 [1,4,13,6,0,8,7,3,0,12,9,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step383624 : Forces 13 101 14 [1,4,0,6,13,8,7,3,0,12,9,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step383625 : Forces 13 101 14 [1,4,0,6,0,8,7,3,13,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step312878 : Forces 13 101 13 [1,4,0,6,0,8,7,3,0,12,9,2] [] Required := by
  refine splitGap ?_ step383622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383623⟩, True.intro⟩, step383624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219700 : Forces 13 101 12 [1,4,0,6,0,8,7,3,0,0,9,2] [] Required := by
  refine splitGap ?_ step312874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312875⟩, True.intro⟩, step312876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312877⟩, step312878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141807 : Forces 13 101 11 [1,4,0,6,0,8,7,3,0,0,9,2] [] Required := by
  refine advance 10 12 ?_ step219700
  decide +kernel

theorem step81191 : Forces 13 101 10 [1,4,0,6,0,8,7,3,0,0,9,2] [] Required := by
  refine advance 6 8 ?_ step141807
  decide +kernel

theorem step38746 : Forces 13 101 9 [1,4,0,6,0,8,7,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step81186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81187⟩, True.intro⟩, step81188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81189⟩, step81190⟩, step81191⟩, True.intro⟩
  decide +kernel

theorem step38747 : Forces 13 101 9 [1,4,0,6,0,0,7,3,8,0,0,2] [] Required := by
  refine priced 9999 [(474,p 0x659314918a40c51caa6414834518828c2),(219,p 0x659314918a40c51c9a239482c518828c2),(110,p 0x32c94a48a52099a294824418820c2),(657,p 0x64a528796294824318818c2),(1314,p 0x5ad6)] ?_
  decide +kernel

theorem step81192 : Forces 13 101 10 [1,4,0,6,0,0,7,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step81193 : Forces 13 101 10 [1,4,9,6,0,0,7,3,0,8,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d454a4a0524e4511ca40a51852882942),(1429,p 0x64c5a8a92940949c8962948)] ?_
  decide +kernel

theorem step81194 : Forces 13 101 10 [1,4,0,6,9,0,7,3,0,8,0,2] [] Required := by
  refine priced 10001 [(842,p 0x3262d464c4a0524e4c8314418834518828c2),(105,p 0x3262d454a4a04a4e44731431882c518828c2),(106,p 0x3262d44c94a0318c24418820c2),(2421,p 0x5ad6)] ?_
  decide +kernel

theorem step219701 : Forces 13 101 12 [1,4,0,6,0,9,7,3,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step219702 : Forces 13 101 12 [1,4,11,6,0,9,7,3,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step219703 : Forces 13 101 12 [1,4,0,6,11,9,7,3,0,8,0,2] [] Required := by
  refine priced 10000 [(889,p 0x64c5a8c96940a49c4a4c2c518828c2),(222,p 0x3262d454a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step219704 : Forces 13 101 12 [1,4,0,6,0,9,7,3,11,8,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step219705 : Forces 13 101 12 [1,4,0,6,0,9,7,3,0,8,11,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step141808 : Forces 13 101 11 [1,4,0,6,0,9,7,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step219701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219702⟩, True.intro⟩, step219703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219704⟩, True.intro⟩, step219705⟩, True.intro⟩
  decide +kernel

theorem step81195 : Forces 13 101 10 [1,4,0,6,0,9,7,3,0,8,0,2] [] Required := by
  refine advance 6 8 ?_ step141808
  decide +kernel

theorem step81196 : Forces 13 101 10 [1,4,0,6,0,0,7,3,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step312879 : Forces 13 101 13 [1,4,0,6,0,0,7,3,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step312880 : Forces 13 101 13 [1,4,12,6,0,0,7,3,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step383626 : Forces 13 101 14 [1,4,0,6,12,0,7,3,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383627 : Forces 13 101 14 [1,4,13,6,12,0,7,3,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step421799 : Forces 13 101 15 [1,4,0,6,12,13,7,3,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421800 : Forces 13 101 15 [1,4,14,6,12,13,7,3,0,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421801 : Forces 13 101 15 [1,4,0,6,12,13,7,3,14,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step383628 : Forces 13 101 14 [1,4,0,6,12,13,7,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step421799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383629 : Forces 13 101 14 [1,4,0,6,12,0,7,3,13,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step312881 : Forces 13 101 13 [1,4,0,6,12,0,7,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step383626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383627⟩, True.intro⟩, True.intro⟩, step383628⟩, True.intro⟩, True.intro⟩, step383629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312882 : Forces 13 101 13 [1,4,0,6,0,12,7,3,0,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step312883 : Forces 13 101 13 [1,4,0,6,0,0,7,3,12,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step219706 : Forces 13 101 12 [1,4,0,6,0,0,7,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step312879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312880⟩, True.intro⟩, step312881⟩, step312882⟩, True.intro⟩, True.intro⟩, step312883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141809 : Forces 13 101 11 [1,4,0,6,0,0,7,3,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step219706
  decide +kernel

theorem step81197 : Forces 13 101 10 [1,4,0,6,0,0,7,3,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step141809
  decide +kernel

theorem step38748 : Forces 13 101 9 [1,4,0,6,0,0,7,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step81192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81193⟩, True.intro⟩, step81194⟩, step81195⟩, True.intro⟩, True.intro⟩, step81196⟩, True.intro⟩, step81197⟩, True.intro⟩
  decide +kernel

theorem step38749 : Forces 13 101 9 [1,4,0,6,0,0,7,3,0,0,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17414 : Forces 13 101 8 [1,4,0,6,0,0,7,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step38743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38744⟩, True.intro⟩, step38745⟩, step38746⟩, True.intro⟩, True.intro⟩, step38747⟩, step38748⟩, step38749⟩, True.intro⟩
  decide +kernel

end Pure13L101
