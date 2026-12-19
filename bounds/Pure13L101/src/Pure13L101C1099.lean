import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7222 : Forces 13 101 7 [1,0,0,3,0,0,0,4,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d34472905962882),(1,p 0x19316a324a504d13c62904922082),(1,p 0x19316a264a5044f34529038e1882)] ?_
  decide +kernel

theorem step35127 : Forces 13 101 9 [1,6,0,3,0,0,0,4,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step35128 : Forces 13 101 9 [1,6,8,3,0,0,0,4,0,5,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94941344d18a40a51852882942),(2,p 0xc98b51529282689a2948),(3,p 0xc98b51325282279a2948),(2,p 0xc98b5132528227962948)] ?_
  decide +kernel

theorem step35129 : Forces 13 101 9 [1,6,0,3,8,0,0,4,0,5,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c989415448314418834518828c2),(527,p 0x64c5a8c98941344831439882c518828c2),(526,p 0x316b1e318c)] ?_
  decide +kernel

theorem step74891 : Forces 13 101 10 [1,6,0,3,0,8,0,4,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74892 : Forces 13 101 10 [1,6,9,3,0,8,0,4,0,5,0,2] [] Required := by
  refine priced 10001 [(278,p 0x3262d464c4a0a9473111ca40c51862883142),(555,p 0x64c5a8a94941320e61a3148),(1389,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step74893 : Forces 13 101 10 [1,6,0,3,9,8,0,4,0,5,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step134740 : Forces 13 101 11 [1,6,0,3,0,8,9,4,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134741 : Forces 13 101 11 [1,6,10,3,0,8,9,4,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step134742 : Forces 13 101 11 [1,6,0,3,10,8,9,4,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step134743 : Forces 13 101 11 [1,6,0,3,0,8,9,4,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step134744 : Forces 13 101 11 [1,6,0,3,0,8,9,4,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step74894 : Forces 13 101 10 [1,6,0,3,0,8,9,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step134740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134741⟩, True.intro⟩, step134742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134743⟩, True.intro⟩, step134744⟩, True.intro⟩
  decide +kernel

theorem step74895 : Forces 13 101 10 [1,6,0,3,0,8,0,4,9,5,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134745 : Forces 13 101 11 [1,6,0,3,0,8,0,4,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134746 : Forces 13 101 11 [1,6,10,3,0,8,0,4,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step134747 : Forces 13 101 11 [1,6,0,3,10,8,0,4,0,5,9,2] [] Required := by
  refine priced 9999 [(727,p 0x64c4a0a92730839441c834618830c2),(182,p 0x64c4a0a92730839441c82c418820c2)] ?_
  decide +kernel

theorem step134748 : Forces 13 101 11 [1,6,0,3,0,8,10,4,0,5,9,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step134749 : Forces 13 101 11 [1,6,0,3,0,8,0,4,10,5,9,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step74896 : Forces 13 101 10 [1,6,0,3,0,8,0,4,0,5,9,2] [] Required := by
  refine splitGap ?_ step134745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134746⟩, True.intro⟩, step134747⟩, True.intro⟩, step134748⟩, True.intro⟩, step134749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35130 : Forces 13 101 9 [1,6,0,3,0,8,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step74891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74892⟩, True.intro⟩, step74893⟩, True.intro⟩, step74894⟩, True.intro⟩, step74895⟩, True.intro⟩, step74896⟩, True.intro⟩
  decide +kernel

theorem step74897 : Forces 13 101 10 [1,6,0,3,0,0,8,4,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step74898 : Forces 13 101 10 [1,6,9,3,0,0,8,4,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step74899 : Forces 13 101 10 [1,6,0,3,9,0,8,4,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step134750 : Forces 13 101 11 [1,6,0,3,0,9,8,4,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134751 : Forces 13 101 11 [1,6,10,3,0,9,8,4,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step134752 : Forces 13 101 11 [1,6,0,3,10,9,8,4,0,5,0,2] [] Required := by
  refine priced 9998 [(345,p 0xc98b519312818938a4984a4a34518828c2),(689,p 0x3262d45ca4a0524e2c518828c2),(173,p 0xc5ac20c6)] ?_
  decide +kernel

theorem step134753 : Forces 13 101 11 [1,6,0,3,0,9,8,4,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step134754 : Forces 13 101 11 [1,6,0,3,0,9,8,4,0,5,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step74900 : Forces 13 101 10 [1,6,0,3,0,9,8,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step134750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134751⟩, True.intro⟩, step134752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134753⟩, True.intro⟩, step134754⟩, True.intro⟩
  decide +kernel

theorem step74901 : Forces 13 101 10 [1,6,0,3,0,0,8,4,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step134755 : Forces 13 101 11 [1,6,0,3,0,0,8,4,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step134756 : Forces 13 101 11 [1,6,10,3,0,0,8,4,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step134757 : Forces 13 101 11 [1,6,0,3,10,0,8,4,0,5,9,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step377178 : Forces 13 101 14 [1,6,0,3,0,10,8,4,0,5,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377179 : Forces 13 101 14 [1,6,13,3,0,10,8,4,0,5,9,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step377180 : Forces 13 101 14 [1,6,0,3,13,10,8,4,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step377181 : Forces 13 101 14 [1,6,0,3,0,10,8,4,13,5,9,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step303643 : Forces 13 101 13 [1,6,0,3,0,10,8,4,0,5,9,2] [] Required := by
  refine splitGap ?_ step377178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377179⟩, True.intro⟩, step377180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211081 : Forces 13 101 12 [1,6,0,3,0,10,8,4,0,5,9,2] [] Required := by
  refine advance 6 8 ?_ step303643
  decide +kernel

theorem step134758 : Forces 13 101 11 [1,6,0,3,0,10,8,4,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step211081
  decide +kernel

theorem step134759 : Forces 13 101 11 [1,6,0,3,0,0,8,4,10,5,9,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step74902 : Forces 13 101 10 [1,6,0,3,0,0,8,4,0,5,9,2] [] Required := by
  refine splitGap ?_ step134755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134756⟩, True.intro⟩, step134757⟩, step134758⟩, True.intro⟩, True.intro⟩, step134759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35131 : Forces 13 101 9 [1,6,0,3,0,0,8,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step74897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74898⟩, True.intro⟩, step74899⟩, step74900⟩, True.intro⟩, True.intro⟩, step74901⟩, True.intro⟩, step74902⟩, True.intro⟩
  decide +kernel

theorem step35132 : Forces 13 101 9 [1,6,0,3,0,0,0,4,8,5,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682689e31482c418820c2),(1,p 0x3262d431692689a314824418820c2),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step74903 : Forces 13 101 10 [1,6,0,3,0,0,0,4,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step74904 : Forces 13 101 10 [1,6,9,3,0,0,0,4,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step74905 : Forces 13 101 10 [1,6,0,3,9,0,0,4,0,5,8,2] [] Required := by
  refine priced 10000 [(333,p 0xc989415448314418834618830c2),(667,p 0xc98941544831441882c518828c2)] ?_
  decide +kernel

theorem step211082 : Forces 13 101 12 [1,6,0,3,0,9,0,4,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211083 : Forces 13 101 12 [1,6,11,3,0,9,0,4,0,5,8,2] [] Required := by
  refine priced 9 [(1,p 0x1929282241cc3462902946),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step211084 : Forces 13 101 12 [1,6,0,3,11,9,0,4,0,5,8,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step211085 : Forces 13 101 12 [1,6,0,3,0,9,11,4,0,5,8,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step211086 : Forces 13 101 12 [1,6,0,3,0,9,0,4,11,5,8,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step134760 : Forces 13 101 11 [1,6,0,3,0,9,0,4,0,5,8,2] [] Required := by
  refine splitGap ?_ step211082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211083⟩, True.intro⟩, step211084⟩, True.intro⟩, step211085⟩, True.intro⟩, step211086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74906 : Forces 13 101 10 [1,6,0,3,0,9,0,4,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step134760
  decide +kernel

theorem step74907 : Forces 13 101 10 [1,6,0,3,0,0,9,4,0,5,8,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step74908 : Forces 13 101 10 [1,6,0,3,0,0,0,4,9,5,8,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step35133 : Forces 13 101 9 [1,6,0,3,0,0,0,4,0,5,8,2] [] Required := by
  refine splitGap ?_ step74903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74904⟩, True.intro⟩, step74905⟩, step74906⟩, step74907⟩, True.intro⟩, step74908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15688 : Forces 13 101 8 [1,6,0,3,0,0,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step35127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35128⟩, True.intro⟩, step35129⟩, step35130⟩, step35131⟩, True.intro⟩, step35132⟩, True.intro⟩, step35133⟩, True.intro⟩
  decide +kernel

theorem step7223 : Forces 13 101 7 [1,6,0,3,0,0,0,4,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step15688
  decide +kernel

theorem step7224 : Forces 13 101 7 [1,0,6,3,0,0,0,4,0,5,0,2] [] Required := by
  refine priced 9998 [(339,p 0xc98b51931282eaa2414818a3162882),(169,p 0xc98b51931282a9a2394818a3162882),(678,p 0xc98b51529282289a314814a3122082),(255,p 0x64c5a8a94941144b14a4122082),(84,p 0xc98b51134b14a40e1882)] ?_
  decide +kernel

theorem step7225 : Forces 13 101 7 [1,0,0,3,6,0,0,4,0,5,0,2] [] Required := by
  refine priced 42 [(1,p 0xc98b51931282e990628831079a3082),(1,p 0xc98b51931282e89062883106962882),(1,p 0xc98b51931282a89062883106962882),(1,p 0xc98b51931282689062873105962882)] ?_
  decide +kernel

theorem step15689 : Forces 13 101 8 [1,0,0,3,0,6,0,4,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step74909 : Forces 13 101 10 [1,7,0,3,0,6,0,4,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74910 : Forces 13 101 10 [1,7,9,3,0,6,0,4,0,5,0,2] [] Required := by
  refine priced 10002 [(370,p 0x3262d464c4a0b94731120a40c51862883142),(186,p 0x3262d464c4a0890730d18a40c51852882942),(555,p 0x64c5a8a94941120e61a2948),(185,p 0x64c5a899294111ce61a2948),(556,p 0x64c5a899294111ce6162948)] ?_
  decide +kernel

theorem step74911 : Forces 13 101 10 [1,7,0,3,9,6,0,4,0,5,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step74912 : Forces 13 101 10 [1,7,0,3,0,6,9,4,0,5,0,2] [] Required := by
  refine priced 10000 [(625,p 0x3262d464c4a0524e292622414834518828c2),(312,p 0x19316a2a525025271a314824418820c2),(313,p 0xc98b51525281a314824418820c2)] ?_
  decide +kernel

theorem step74913 : Forces 13 101 10 [1,7,0,3,0,6,0,4,9,5,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134761 : Forces 13 101 11 [1,7,0,3,0,6,0,4,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134762 : Forces 13 101 11 [1,7,10,3,0,6,0,4,0,5,9,2] [] Required := by
  refine priced 9999 [(588,p 0x1931282641cc3462902946),(2353,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step134763 : Forces 13 101 11 [1,7,0,3,10,6,0,4,0,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step134764 : Forces 13 101 11 [1,7,0,3,0,6,10,4,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step134765 : Forces 13 101 11 [1,7,0,3,0,6,0,4,10,5,9,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step74914 : Forces 13 101 10 [1,7,0,3,0,6,0,4,0,5,9,2] [] Required := by
  refine splitGap ?_ step134761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134762⟩, True.intro⟩, step134763⟩, True.intro⟩, step134764⟩, True.intro⟩, step134765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35134 : Forces 13 101 9 [1,7,0,3,0,6,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step74909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74910⟩, True.intro⟩, step74911⟩, True.intro⟩, step74912⟩, True.intro⟩, step74913⟩, True.intro⟩, step74914⟩, True.intro⟩
  decide +kernel

theorem step15690 : Forces 13 101 8 [1,7,0,3,0,6,0,4,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step35134
  decide +kernel

theorem step15691 : Forces 13 101 8 [1,0,7,3,0,6,0,4,0,5,0,2] [] Required := by
  refine priced 10004 [(156,p 0x64c5a8c98941528e62241481ca31a3082),(313,p 0x64c5a8c98941528e61e314818a3122082),(1094,p 0x64c5a8a94941120e61a314814a3122082)] ?_
  decide +kernel

theorem step15692 : Forces 13 101 8 [1,0,0,3,7,6,0,4,0,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step15693 : Forces 13 101 8 [1,0,0,3,0,6,7,4,0,5,0,2] [] Required := by
  refine priced 10003 [(676,p 0x64c5a8c98940b49c524c4482907962882),(405,p 0x19316a2a4a503452904922082),(68,p 0x64c5a848a1082),(1013,p 0x316b0a1082)] ?_
  decide +kernel

theorem step15694 : Forces 13 101 8 [1,0,0,3,0,6,0,4,7,5,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682649cc4472905962882),(666,p 0x3262d431692641cc3c62904922082)] ?_
  decide +kernel

theorem step35135 : Forces 13 101 9 [1,0,0,3,0,6,0,4,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step35136 : Forces 13 101 9 [1,8,0,3,0,6,0,4,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step35137 : Forces 13 101 9 [1,0,8,3,0,6,0,4,0,5,7,2] [] Required := by
  refine priced 10000 [(172,p 0xc98941930e622414820a31a3082),(345,p 0xc98941320e622314818a3122082),(345,p 0xc94941120e61e314818a3122082),(690,p 0x5494a0890730d14a4122082)] ?_
  decide +kernel

theorem step35138 : Forces 13 101 9 [1,0,0,3,8,6,0,4,0,5,7,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step35139 : Forces 13 101 9 [1,0,0,3,0,6,8,4,0,5,7,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step35140 : Forces 13 101 9 [1,0,0,3,0,6,0,4,8,5,7,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step15695 : Forces 13 101 8 [1,0,0,3,0,6,0,4,0,5,7,2] [] Required := by
  refine splitGap ?_ step35135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35136⟩, step35137⟩, True.intro⟩, step35138⟩, True.intro⟩, step35139⟩, True.intro⟩, step35140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7226 : Forces 13 101 7 [1,0,0,3,0,6,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step15689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15690⟩, step15691⟩, True.intro⟩, step15692⟩, True.intro⟩, step15693⟩, True.intro⟩, step15694⟩, True.intro⟩, step15695⟩, True.intro⟩
  decide +kernel

theorem step15696 : Forces 13 101 8 [1,0,0,3,0,0,6,4,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931281293934472905962882),(1,p 0xc98b51925281293913c62904922082),(1,p 0x64c5a8992940f34529038e1882)] ?_
  decide +kernel

theorem step74915 : Forces 13 101 10 [1,7,0,3,0,0,6,4,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step74916 : Forces 13 101 10 [1,7,9,3,0,0,6,4,0,5,0,2] [] Required := by
  refine priced 10006 [(556,p 0x3262d464c4a0624e55120a40c51852882942),(1111,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step74917 : Forces 13 101 10 [1,7,0,3,9,0,6,4,0,5,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step74918 : Forces 13 101 10 [1,7,0,3,0,9,6,4,0,5,0,2] [] Required := by
  refine priced 10003 [(391,p 0x3262d464c4a0624e29262241483c518828c2),(78,p 0x19316a2a525025272239482c418820c2),(781,p 0x19316a2a525025271e314824418820c2),(78,p 0xc98b51525281e314824418820c2),(2344,p 0x5ad6)] ?_
  decide +kernel

theorem step74919 : Forces 13 101 10 [1,7,0,3,0,0,6,4,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step303644 : Forces 13 101 13 [1,7,0,3,0,0,6,4,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step303645 : Forces 13 101 13 [1,7,12,3,0,0,6,4,0,5,9,2] [] Required := by
  refine priced 2 [(1,p 0xa4a47962948)] ?_
  decide +kernel

theorem step303646 : Forces 13 101 13 [1,7,0,3,12,0,6,4,0,5,9,2] [] Required := by
  refine priced 20 [(2,p 0x64c4a0524e44831441882c518828c2),(1,p 0x731820c6)] ?_
  decide +kernel

theorem step377182 : Forces 13 101 14 [1,7,0,3,0,12,6,4,0,5,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377183 : Forces 13 101 14 [1,7,13,3,0,12,6,4,0,5,9,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step377184 : Forces 13 101 14 [1,7,0,3,13,12,6,4,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step377185 : Forces 13 101 14 [1,7,0,3,0,12,6,4,13,5,9,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step303647 : Forces 13 101 13 [1,7,0,3,0,12,6,4,0,5,9,2] [] Required := by
  refine splitGap ?_ step377182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377183⟩, True.intro⟩, step377184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303648 : Forces 13 101 13 [1,7,0,3,0,0,6,4,12,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step211087 : Forces 13 101 12 [1,7,0,3,0,0,6,4,0,5,9,2] [] Required := by
  refine splitGap ?_ step303644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303645⟩, True.intro⟩, step303646⟩, step303647⟩, True.intro⟩, True.intro⟩, step303648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134766 : Forces 13 101 11 [1,7,0,3,0,0,6,4,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step211087
  decide +kernel

theorem step74920 : Forces 13 101 10 [1,7,0,3,0,0,6,4,0,5,9,2] [] Required := by
  refine advance 6 8 ?_ step134766
  decide +kernel

theorem step35141 : Forces 13 101 9 [1,7,0,3,0,0,6,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step74915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74916⟩, True.intro⟩, step74917⟩, step74918⟩, True.intro⟩, True.intro⟩, step74919⟩, True.intro⟩, step74920⟩, True.intro⟩
  decide +kernel

theorem step15697 : Forces 13 101 8 [1,7,0,3,0,0,6,4,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step35141
  decide +kernel

theorem step15698 : Forces 13 101 8 [1,0,7,3,0,0,6,4,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 10 ?_
  decide +kernel

theorem step15699 : Forces 13 101 8 [1,0,0,3,7,0,6,4,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 10 ?_
  decide +kernel

theorem step15700 : Forces 13 101 8 [1,0,0,3,0,7,6,4,0,5,0,2] [] Required := by
  refine priced 10003 [(676,p 0x64c5a8c98940b49c524c4482907962882),(405,p 0x19316a2a4a503452904922082),(68,p 0x64c5a848a1082),(1013,p 0x316b0a1082)] ?_
  decide +kernel

theorem step15701 : Forces 13 101 8 [1,0,0,3,0,0,6,4,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b4134472905962882),(1,p 0x19316a18b4913c62904922082),(1,p 0xc98b50f34529038e1882)] ?_
  decide +kernel

theorem step15702 : Forces 13 101 8 [1,0,0,3,0,0,6,4,0,5,7,2] [] Required := by
  refine priced 9998 [(714,p 0x1931281893934482905962882),(715,p 0x12948f2c529048a1082),(714,p 0x34529448a1082),(714,p 0x631838a1082)] ?_
  decide +kernel

theorem step7227 : Forces 13 101 7 [1,0,0,3,0,0,6,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step15696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15697⟩, step15698⟩, True.intro⟩, step15699⟩, step15700⟩, True.intro⟩, True.intro⟩, step15701⟩, True.intro⟩, step15702⟩, True.intro⟩
  decide +kernel

theorem step7228 : Forces 13 101 7 [1,0,0,3,0,0,0,4,6,5,0,2] [] Required := by
  refine priced 10000 [(667,p 0xc98b50c5a462d04d34472905962882),(666,p 0x64c5a862d24d13c62904922082)] ?_
  decide +kernel

theorem step15703 : Forces 13 101 8 [1,0,0,3,0,0,0,4,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step15704 : Forces 13 101 8 [1,7,0,3,0,0,0,4,0,5,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15705 : Forces 13 101 8 [1,0,7,3,0,0,0,4,0,5,6,2] [] Required := by
  refine priced 9999 [(138,p 0x19312832ba2414820a31a3082),(181,p 0x19312832aa2414820a3162882),(69,p 0x1931282689a314818a3162882),(293,p 0x1931282289a314814a3122082),(810,p 0x1525282289a294814a3122082)] ?_
  decide +kernel

theorem step15706 : Forces 13 101 8 [1,0,0,3,7,0,0,4,0,5,6,2] [] Required := by
  refine priced 10003 [(57,p 0x1931283299262883106962882),(227,p 0x1931282e89062883106962882),(511,p 0x1931282689062883106962882),(228,p 0x1931282689062873105962882),(57,p 0x4a5244d18c50a1082),(170,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step74921 : Forces 13 101 10 [1,0,0,3,0,7,0,4,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step303649 : Forces 13 101 13 [1,9,0,3,0,7,0,4,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303650 : Forces 13 101 13 [1,9,12,3,0,7,0,4,0,5,6,2] [] Required := by
  refine priced 10000 [(196,p 0x1931282641cc3c62903146),(196,p 0xc98941320e61a3148),(196,p 0xc94941120e61a3148),(1765,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step303651 : Forces 13 101 13 [1,9,0,3,12,7,0,4,0,5,6,2] [] Required := by
  refine priced 20 [(1,p 0x64c4a0a92730839441c834518828c2),(1,p 0x64c4a0990730839441c834518828c2)] ?_
  decide +kernel

theorem step418285 : Forces 13 101 15 [1,9,0,3,0,7,12,4,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418286 : Forces 13 101 15 [1,9,14,3,0,7,12,4,0,5,6,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step438527 : Forces 13 101 16 [1,9,0,3,14,7,12,4,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438528 : Forces 13 101 16 [1,9,15,3,14,7,12,4,0,5,6,2] [] Required := by
  refine collision 1 3 3 6 24 ?_
  decide +kernel

theorem step438529 : Forces 13 101 16 [1,9,0,3,14,7,12,4,15,5,6,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step418287 : Forces 13 101 15 [1,9,0,3,14,7,12,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step438527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418288 : Forces 13 101 15 [1,9,0,3,0,7,12,4,14,5,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step377186 : Forces 13 101 14 [1,9,0,3,0,7,12,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step418285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418286⟩, True.intro⟩, step418287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303652 : Forces 13 101 13 [1,9,0,3,0,7,12,4,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step377186
  decide +kernel

theorem step303653 : Forces 13 101 13 [1,9,0,3,0,7,0,4,12,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211088 : Forces 13 101 12 [1,9,0,3,0,7,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step303649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303650⟩, True.intro⟩, step303651⟩, True.intro⟩, step303652⟩, True.intro⟩, step303653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134767 : Forces 13 101 11 [1,9,0,3,0,7,0,4,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step211088
  decide +kernel

theorem step74922 : Forces 13 101 10 [1,9,0,3,0,7,0,4,0,5,6,2] [] Required := by
  refine advance 0 2 ?_ step134767
  decide +kernel

theorem step74923 : Forces 13 101 10 [1,0,9,3,0,7,0,4,0,5,6,2] [] Required := by
  refine priced 10005 [(429,p 0xc98941928e62241481ca31a3082),(428,p 0xc94941120e61a314814a3122082),(286,p 0xb94941120e61a314814a3122082),(714,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step74924 : Forces 13 101 10 [1,0,0,3,9,7,0,4,0,5,6,2] [] Required := by
  refine priced 10002 [(161,p 0xc98941524e610728839089a3082),(323,p 0xc98941524e61072883906962882),(161,p 0xc98941324e61072883906962882),(161,p 0xc98941324e61072873905962882),(162,p 0xc98941320e61072873905962882)] ?_
  decide +kernel

theorem step74925 : Forces 13 101 10 [1,0,0,3,0,7,9,4,0,5,6,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step74926 : Forces 13 101 10 [1,0,0,3,0,7,0,4,9,5,6,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step35142 : Forces 13 101 9 [1,0,0,3,0,7,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step74921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74922⟩, step74923⟩, True.intro⟩, step74924⟩, True.intro⟩, step74925⟩, True.intro⟩, step74926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15707 : Forces 13 101 8 [1,0,0,3,0,7,0,4,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step35142
  decide +kernel

theorem step15708 : Forces 13 101 8 [1,0,0,3,0,0,7,4,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step15709 : Forces 13 101 8 [1,0,0,3,0,0,0,4,7,5,6,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step7229 : Forces 13 101 7 [1,0,0,3,0,0,0,4,0,5,6,2] [] Required := by
  refine splitGap ?_ step15703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15704⟩, step15705⟩, True.intro⟩, step15706⟩, step15707⟩, step15708⟩, True.intro⟩, step15709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2886 : Forces 13 101 6 [1,0,0,3,0,0,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step7222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7223⟩, step7224⟩, True.intro⟩, step7225⟩, step7226⟩, step7227⟩, True.intro⟩, step7228⟩, True.intro⟩, step7229⟩, True.intro⟩
  decide +kernel

end Pure13L101
