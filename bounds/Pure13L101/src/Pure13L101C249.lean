import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4733 : Forces 13 101 7 [1,0,0,2,0,0,0,4,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d34472905962882),(1,p 0xcb24a504d13c62904922082),(1,p 0xca64a5044f34529038e1882)] ?_
  decide +kernel

theorem step56243 : Forces 13 101 10 [1,6,0,2,0,0,0,4,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step56244 : Forces 13 101 10 [1,6,9,2,0,0,0,4,0,0,5,3] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step56245 : Forces 13 101 10 [1,6,0,2,9,0,0,4,0,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x32c98941344831441882c518828c2)] ?_
  decide +kernel

theorem step108158 : Forces 13 101 11 [1,6,0,2,0,9,0,4,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108159 : Forces 13 101 11 [1,6,10,2,0,9,0,4,0,0,5,3] [] Required := by
  refine priced 20 [(1,p 0x6592d282641cc3462902946),(3,p 0x65525282241cc3462902946)] ?_
  decide +kernel

theorem step108160 : Forces 13 101 11 [1,6,0,2,10,9,0,4,0,0,5,3] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step174623 : Forces 13 101 12 [1,6,0,2,0,9,10,4,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174624 : Forces 13 101 12 [1,6,11,2,0,9,10,4,0,0,5,3] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step174625 : Forces 13 101 12 [1,6,0,2,11,9,10,4,0,0,5,3] [] Required := by
  refine priced 10001 [(667,p 0x32c98940a49c4a4c34518828c2),(333,p 0x1964b4a04a4e34518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step262727 : Forces 13 101 13 [1,6,0,2,0,9,10,4,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262728 : Forces 13 101 13 [1,6,12,2,0,9,10,4,11,0,5,3] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step262729 : Forces 13 101 13 [1,6,0,2,12,9,10,4,11,0,5,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step262730 : Forces 13 101 13 [1,6,0,2,0,9,10,4,11,12,5,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step174626 : Forces 13 101 12 [1,6,0,2,0,9,10,4,11,0,5,3] [] Required := by
  refine splitGap ?_ step262727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262728⟩, True.intro⟩, step262729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174627 : Forces 13 101 12 [1,6,0,2,0,9,10,4,0,11,5,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step108161 : Forces 13 101 11 [1,6,0,2,0,9,10,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step174623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174624⟩, True.intro⟩, step174625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174626⟩, step174627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174628 : Forces 13 101 12 [1,6,0,2,0,9,0,4,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174629 : Forces 13 101 12 [1,6,11,2,0,9,0,4,10,0,5,3] [] Required := by
  refine priced 8 [(1,p 0xc94a49320e61a3148),(1,p 0xc94a4911ce61a3148)] ?_
  decide +kernel

theorem step174630 : Forces 13 101 12 [1,6,0,2,11,9,0,4,10,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730839441c834518828c2),(527,p 0xc98a48c520992730739439c82c518828c2)] ?_
  decide +kernel

theorem step262731 : Forces 13 101 13 [1,6,0,2,0,9,11,4,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262732 : Forces 13 101 13 [1,6,12,2,0,9,11,4,10,0,5,3] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step262733 : Forces 13 101 13 [1,6,0,2,12,9,11,4,10,0,5,3] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step262734 : Forces 13 101 13 [1,6,0,2,0,9,11,4,10,12,5,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step174631 : Forces 13 101 12 [1,6,0,2,0,9,11,4,10,0,5,3] [] Required := by
  refine splitGap ?_ step262731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262732⟩, True.intro⟩, step262733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174632 : Forces 13 101 12 [1,6,0,2,0,9,0,4,10,11,5,3] [] Required := by
  refine priced 25 [(1,p 0x1528e622414834618830c2),(1,p 0x1324e61e39482c418820c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step108162 : Forces 13 101 11 [1,6,0,2,0,9,0,4,10,0,5,3] [] Required := by
  refine splitGap ?_ step174628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174629⟩, True.intro⟩, step174630⟩, True.intro⟩, step174631⟩, True.intro⟩, True.intro⟩, step174632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174633 : Forces 13 101 12 [1,6,0,2,0,9,0,4,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174634 : Forces 13 101 12 [1,6,11,2,0,9,0,4,0,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step174635 : Forces 13 101 12 [1,6,0,2,11,9,0,4,0,10,5,3] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step174636 : Forces 13 101 12 [1,6,0,2,0,9,11,4,0,10,5,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step174637 : Forces 13 101 12 [1,6,0,2,0,9,0,4,11,10,5,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step108163 : Forces 13 101 11 [1,6,0,2,0,9,0,4,0,10,5,3] [] Required := by
  refine splitGap ?_ step174633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174634⟩, True.intro⟩, step174635⟩, True.intro⟩, step174636⟩, True.intro⟩, step174637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56246 : Forces 13 101 10 [1,6,0,2,0,9,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step108158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108159⟩, True.intro⟩, step108160⟩, True.intro⟩, step108161⟩, True.intro⟩, step108162⟩, step108163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108164 : Forces 13 101 11 [1,6,0,2,0,0,9,4,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step108165 : Forces 13 101 11 [1,6,10,2,0,0,9,4,0,0,5,3] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step108166 : Forces 13 101 11 [1,6,0,2,10,0,9,4,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step174638 : Forces 13 101 12 [1,6,0,2,0,10,9,4,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174639 : Forces 13 101 12 [1,6,11,2,0,10,9,4,0,0,5,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step174640 : Forces 13 101 12 [1,6,0,2,11,10,9,4,0,0,5,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step262735 : Forces 13 101 13 [1,6,0,2,0,10,9,4,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262736 : Forces 13 101 13 [1,6,12,2,0,10,9,4,11,0,5,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step262737 : Forces 13 101 13 [1,6,0,2,12,10,9,4,11,0,5,3] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step262738 : Forces 13 101 13 [1,6,0,2,0,10,9,4,11,12,5,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step174641 : Forces 13 101 12 [1,6,0,2,0,10,9,4,11,0,5,3] [] Required := by
  refine splitGap ?_ step262735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262736⟩, True.intro⟩, step262737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174642 : Forces 13 101 12 [1,6,0,2,0,10,9,4,0,11,5,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step108167 : Forces 13 101 11 [1,6,0,2,0,10,9,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step174638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174639⟩, True.intro⟩, step174640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174641⟩, step174642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108168 : Forces 13 101 11 [1,6,0,2,0,0,9,4,10,0,5,3] [] Required := by
  refine priced 10000 [(769,p 0x19314918a40b51c9a2414834518828c2),(385,p 0x64a524896294824418820c2)] ?_
  decide +kernel

theorem step174643 : Forces 13 101 12 [1,6,0,2,0,0,9,4,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step174644 : Forces 13 101 12 [1,6,11,2,0,0,9,4,0,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step174645 : Forces 13 101 12 [1,6,0,2,11,0,9,4,0,10,5,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step262739 : Forces 13 101 13 [1,6,0,2,0,11,9,4,0,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262740 : Forces 13 101 13 [1,6,12,2,0,11,9,4,0,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step262741 : Forces 13 101 13 [1,6,0,2,12,11,9,4,0,10,5,3] [] Required := by
  refine priced 10004 [(870,p 0xc98940a49c4a4c34518828c2),(217,p 0x264a5024418820c2)] ?_
  decide +kernel

theorem step262742 : Forces 13 101 13 [1,6,0,2,0,11,9,4,12,10,5,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step174646 : Forces 13 101 12 [1,6,0,2,0,11,9,4,0,10,5,3] [] Required := by
  refine splitGap ?_ step262739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262740⟩, True.intro⟩, step262741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174647 : Forces 13 101 12 [1,6,0,2,0,0,9,4,11,10,5,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step108169 : Forces 13 101 11 [1,6,0,2,0,0,9,4,0,10,5,3] [] Required := by
  refine splitGap ?_ step174643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174644⟩, True.intro⟩, step174645⟩, step174646⟩, True.intro⟩, True.intro⟩, step174647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56247 : Forces 13 101 10 [1,6,0,2,0,0,9,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step108164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108165⟩, True.intro⟩, step108166⟩, step108167⟩, True.intro⟩, True.intro⟩, step108168⟩, step108169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108170 : Forces 13 101 11 [1,6,0,2,0,0,0,4,9,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step108171 : Forces 13 101 11 [1,6,10,2,0,0,0,4,9,0,5,3] [] Required := by
  refine priced 3 [(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step108172 : Forces 13 101 11 [1,6,0,2,10,0,0,4,9,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step174648 : Forces 13 101 12 [1,6,0,2,0,10,0,4,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174649 : Forces 13 101 12 [1,6,11,2,0,10,0,4,9,0,5,3] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step174650 : Forces 13 101 12 [1,6,0,2,11,10,0,4,9,0,5,3] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step262743 : Forces 13 101 13 [1,6,0,2,0,10,11,4,9,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262744 : Forces 13 101 13 [1,6,12,2,0,10,11,4,9,0,5,3] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step262745 : Forces 13 101 13 [1,6,0,2,12,10,11,4,9,0,5,3] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step262746 : Forces 13 101 13 [1,6,0,2,0,10,11,4,9,12,5,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step174651 : Forces 13 101 12 [1,6,0,2,0,10,11,4,9,0,5,3] [] Required := by
  refine splitGap ?_ step262743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262744⟩, True.intro⟩, step262745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174652 : Forces 13 101 12 [1,6,0,2,0,10,0,4,9,11,5,3] [] Required := by
  refine priced 25 [(1,p 0x1528e622414834618830c2),(1,p 0x1324e61e39482c418820c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step108173 : Forces 13 101 11 [1,6,0,2,0,10,0,4,9,0,5,3] [] Required := by
  refine splitGap ?_ step174648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174649⟩, True.intro⟩, step174650⟩, True.intro⟩, step174651⟩, True.intro⟩, True.intro⟩, step174652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108174 : Forces 13 101 11 [1,6,0,2,0,0,10,4,9,0,5,3] [] Required := by
  refine priced 101 [(7,p 0x19314918a40b51c9a2414834518828c2),(1,p 0xc98a48b52099a31482c418820c2),(4,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step108175 : Forces 13 101 11 [1,6,0,2,0,0,0,4,9,10,5,3] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step56248 : Forces 13 101 10 [1,6,0,2,0,0,0,4,9,0,5,3] [] Required := by
  refine splitGap ?_ step108170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108171⟩, True.intro⟩, step108172⟩, step108173⟩, step108174⟩, True.intro⟩, True.intro⟩, step108175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108176 : Forces 13 101 11 [1,6,0,2,0,0,0,4,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step108177 : Forces 13 101 11 [1,6,10,2,0,0,0,4,0,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step108178 : Forces 13 101 11 [1,6,0,2,10,0,0,4,0,9,5,3] [] Required := by
  refine priced 10 [(1,p 0xc989415448314418834518828c2)] ?_
  decide +kernel

theorem step174653 : Forces 13 101 12 [1,6,0,2,0,10,0,4,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174654 : Forces 13 101 12 [1,6,11,2,0,10,0,4,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step174655 : Forces 13 101 12 [1,6,0,2,11,10,0,4,0,9,5,3] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step262747 : Forces 13 101 13 [1,6,0,2,0,10,11,4,0,9,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262748 : Forces 13 101 13 [1,6,12,2,0,10,11,4,0,9,5,3] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step262749 : Forces 13 101 13 [1,6,0,2,12,10,11,4,0,9,5,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step262750 : Forces 13 101 13 [1,6,0,2,0,10,11,4,12,9,5,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step174656 : Forces 13 101 12 [1,6,0,2,0,10,11,4,0,9,5,3] [] Required := by
  refine splitGap ?_ step262747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262748⟩, True.intro⟩, step262749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174657 : Forces 13 101 12 [1,6,0,2,0,10,0,4,11,9,5,3] [] Required := by
  refine priced 25 [(1,p 0x1528e622414834618830c2),(1,p 0x1324e61e39482c418820c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step108179 : Forces 13 101 11 [1,6,0,2,0,10,0,4,0,9,5,3] [] Required := by
  refine splitGap ?_ step174653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174654⟩, True.intro⟩, step174655⟩, True.intro⟩, step174656⟩, True.intro⟩, step174657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108180 : Forces 13 101 11 [1,6,0,2,0,0,10,4,0,9,5,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step108181 : Forces 13 101 11 [1,6,0,2,0,0,0,4,10,9,5,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step56249 : Forces 13 101 10 [1,6,0,2,0,0,0,4,0,9,5,3] [] Required := by
  refine splitGap ?_ step108176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108177⟩, True.intro⟩, step108178⟩, step108179⟩, step108180⟩, True.intro⟩, step108181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25429 : Forces 13 101 9 [1,6,0,2,0,0,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step56243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56244⟩, True.intro⟩, step56245⟩, step56246⟩, step56247⟩, True.intro⟩, step56248⟩, step56249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11518 : Forces 13 101 8 [1,6,0,2,0,0,0,4,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step25429
  decide +kernel

theorem step4734 : Forces 13 101 7 [1,6,0,2,0,0,0,4,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step11518
  decide +kernel

theorem step4735 : Forces 13 101 7 [1,0,6,2,0,0,0,4,0,0,5,3] [] Required := by
  refine collision 2 4 10 12 8 ?_
  decide +kernel

theorem step4736 : Forces 13 101 7 [1,0,0,2,6,0,0,4,0,0,5,3] [] Required := by
  refine collision 3 5 10 12 8 ?_
  decide +kernel

theorem step11519 : Forces 13 101 8 [1,0,0,2,0,6,0,4,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step11520 : Forces 13 101 8 [1,7,0,2,0,6,0,4,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11521 : Forces 13 101 8 [1,0,7,2,0,6,0,4,0,0,5,3] [] Required := by
  refine priced 100 [(1,p 0x32c98941930e622414820a31a3082),(9,p 0x32c94941324e61a314818a3122082),(6,p 0x32992941120e61a314814a3122082),(4,p 0xa52839ce)] ?_
  decide +kernel

theorem step11522 : Forces 13 101 8 [1,0,0,2,7,6,0,4,0,0,5,3] [] Required := by
  refine priced 10001 [(250,p 0x32c98941324e610728839079a3082),(750,p 0x32c98941324e61072873905962882),(167,p 0x18a5111ce60a1082)] ?_
  decide +kernel

theorem step11523 : Forces 13 101 8 [1,0,0,2,0,6,7,4,0,0,5,3] [] Required := by
  refine priced 10001 [(333,p 0x32c98940a49c4a4c4482906962882),(334,p 0x32c98940a49c4a4c4482906922082),(666,p 0x195494a04a4e3462904922082),(667,p 0x294a0a1082)] ?_
  decide +kernel

theorem step11524 : Forces 13 101 8 [1,0,0,2,0,6,0,4,7,0,5,3] [] Required := by
  refine priced 10004 [(117,p 0x32629231483261cc4c929089e3882),(13,p 0x32629231483261cc4482906962882),(325,p 0x32629231482a49cc4482906962882),(13,p 0x32629231482a49cc4482906922082),(571,p 0x3262922d482649cc3462906922082),(13,p 0x3262922d482649cc3462904922082)] ?_
  decide +kernel

theorem step56250 : Forces 13 101 10 [1,0,0,2,0,6,0,4,0,7,5,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step174658 : Forces 13 101 12 [1,9,0,2,0,6,0,4,0,7,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174659 : Forces 13 101 12 [1,9,11,2,0,6,0,4,0,7,5,3] [] Required := by
  refine priced 11 [(1,p 0x192d282241cc3462902946),(2,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step174660 : Forces 13 101 12 [1,9,0,2,11,6,0,4,0,7,5,3] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step174661 : Forces 13 101 12 [1,9,0,2,0,6,11,4,0,7,5,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step174662 : Forces 13 101 12 [1,9,0,2,0,6,0,4,11,7,5,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step108182 : Forces 13 101 11 [1,9,0,2,0,6,0,4,0,7,5,3] [] Required := by
  refine splitGap ?_ step174658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174659⟩, True.intro⟩, step174660⟩, True.intro⟩, step174661⟩, True.intro⟩, step174662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56251 : Forces 13 101 10 [1,9,0,2,0,6,0,4,0,7,5,3] [] Required := by
  refine advance 0 2 ?_ step108182
  decide +kernel

theorem step56252 : Forces 13 101 10 [1,0,9,2,0,6,0,4,0,7,5,3] [] Required := by
  refine priced 10003 [(333,p 0xc98941524e61e394818a3122082),(334,p 0xc98941324e61e314818a3122082),(1000,p 0xa92941120e61a314814a3122082)] ?_
  decide +kernel

theorem step56253 : Forces 13 101 10 [1,0,0,2,9,6,0,4,0,7,5,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step56254 : Forces 13 101 10 [1,0,0,2,0,6,9,4,0,7,5,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step56255 : Forces 13 101 10 [1,0,0,2,0,6,0,4,9,7,5,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step25430 : Forces 13 101 9 [1,0,0,2,0,6,0,4,0,7,5,3] [] Required := by
  refine splitGap ?_ step56250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56251⟩, step56252⟩, True.intro⟩, step56253⟩, True.intro⟩, step56254⟩, True.intro⟩, step56255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11525 : Forces 13 101 8 [1,0,0,2,0,6,0,4,0,7,5,3] [] Required := by
  refine advance 10 12 ?_ step25430
  decide +kernel

theorem step4737 : Forces 13 101 7 [1,0,0,2,0,6,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step11519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11520⟩, step11521⟩, True.intro⟩, step11522⟩, True.intro⟩, step11523⟩, True.intro⟩, step11524⟩, step11525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4738 : Forces 13 101 7 [1,0,0,2,0,0,6,4,0,0,5,3] [] Required := by
  refine priced 10000 [(769,p 0x65931281693934482906962882),(385,p 0x3299294112c52904922082),(192,p 0x5a9418c60a1082),(192,p 0x18c60a1082),(385,p 0xa1082)] ?_
  decide +kernel

theorem step4739 : Forces 13 101 7 [1,0,0,2,0,0,0,4,6,0,5,3] [] Required := by
  refine priced 10000 [(806,p 0x64c52462904d34472905962882),(162,p 0x64c52462904d33c72905922082),(161,p 0x64c5245a904d33462905922082),(242,p 0x44631848a1082),(242,p 0x18c60a1082)] ?_
  decide +kernel

theorem step11526 : Forces 13 101 8 [1,0,0,2,0,0,0,4,0,6,5,3] [7] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step11527 : Forces 13 101 8 [1,7,0,2,0,0,0,4,0,6,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11528 : Forces 13 101 8 [1,0,7,2,0,0,0,4,0,6,5,3] [] Required := by
  refine priced 10004 [(422,p 0x1931282e9a241481ca3162882),(458,p 0x1931282289a314814a3122082),(325,p 0x1525282289a314814a3122082),(301,p 0x12949144b14a4122082),(60,p 0x111cc60a1082)] ?_
  decide +kernel

theorem step11529 : Forces 13 101 8 [1,0,0,2,7,0,0,4,0,6,5,3] [] Required := by
  refine priced 10 [(1,p 0x1931282a89062883106962882)] ?_
  decide +kernel

theorem step56256 : Forces 13 101 10 [1,0,0,2,0,7,0,4,0,6,5,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step262751 : Forces 13 101 13 [1,9,0,2,0,7,0,4,0,6,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262752 : Forces 13 101 13 [1,9,12,2,0,7,0,4,0,6,5,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step262753 : Forces 13 101 13 [1,9,0,2,12,7,0,4,0,6,5,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step353224 : Forces 13 101 14 [1,9,0,2,0,7,12,4,0,6,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353225 : Forces 13 101 14 [1,9,13,2,0,7,12,4,0,6,5,3] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step353226 : Forces 13 101 14 [1,9,0,2,13,7,12,4,0,6,5,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e34518828c2)] ?_
  decide +kernel

theorem step353227 : Forces 13 101 14 [1,9,0,2,0,7,12,4,13,6,5,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step262754 : Forces 13 101 13 [1,9,0,2,0,7,12,4,0,6,5,3] [] Required := by
  refine splitGap ?_ step353224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353225⟩, True.intro⟩, step353226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262755 : Forces 13 101 13 [1,9,0,2,0,7,0,4,12,6,5,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174663 : Forces 13 101 12 [1,9,0,2,0,7,0,4,0,6,5,3] [] Required := by
  refine splitGap ?_ step262751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262752⟩, True.intro⟩, step262753⟩, True.intro⟩, step262754⟩, True.intro⟩, step262755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108183 : Forces 13 101 11 [1,9,0,2,0,7,0,4,0,6,5,3] [] Required := by
  refine advance 9 11 ?_ step174663
  decide +kernel

theorem step56257 : Forces 13 101 10 [1,9,0,2,0,7,0,4,0,6,5,3] [] Required := by
  refine advance 0 2 ?_ step108183
  decide +kernel

theorem step56258 : Forces 13 101 10 [1,0,9,2,0,7,0,4,0,6,5,3] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step56259 : Forces 13 101 10 [1,0,0,2,9,7,0,4,0,6,5,3] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step56260 : Forces 13 101 10 [1,0,0,2,0,7,9,4,0,6,5,3] [] Required := by
  refine priced 9998 [(833,p 0xc98940b49c4a4c4482906962882),(834,p 0x48a1082)] ?_
  decide +kernel

theorem step56261 : Forces 13 101 10 [1,0,0,2,0,7,0,4,9,6,5,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step25431 : Forces 13 101 9 [1,0,0,2,0,7,0,4,0,6,5,3] [] Required := by
  refine splitGap ?_ step56256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56257⟩, step56258⟩, True.intro⟩, step56259⟩, True.intro⟩, step56260⟩, True.intro⟩, step56261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11530 : Forces 13 101 8 [1,0,0,2,0,7,0,4,0,6,5,3] [] Required := by
  refine advance 10 12 ?_ step25431
  decide +kernel

theorem step11531 : Forces 13 101 8 [1,0,0,2,0,0,7,4,0,6,5,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step11532 : Forces 13 101 8 [1,0,0,2,0,0,0,4,7,6,5,3] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step4740 : Forces 13 101 7 [1,0,0,2,0,0,0,4,0,6,5,3] [] Required := by
  refine splitGap ?_ step11526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11527⟩, step11528⟩, True.intro⟩, step11529⟩, step11530⟩, step11531⟩, True.intro⟩, step11532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1702 : Forces 13 101 6 [1,0,0,2,0,0,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step4733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4734⟩, step4735⟩, True.intro⟩, step4736⟩, step4737⟩, step4738⟩, True.intro⟩, step4739⟩, step4740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step488 : Forces 13 101 5 [1,0,0,2,0,0,0,0,4,0,0,3] [] Required := by
  refine priced 10000 [(303,p 0x32c98a4995533c72906962882),(152,p 0x32c98a4994d33c72905962882),(151,p 0x32c98a4974d33c72905962882),(152,p 0x32c98a4974d33c72905922082),(454,p 0x32c98a4954d33c72905922082),(758,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step1703 : Forces 13 101 6 [1,0,0,2,0,0,0,0,0,4,0,3] [5] Required := by
  refine priced 18 [(1,p 0x3262d46594d34472905962882),(1,p 0x3262d46534d13c62904922082),(1,p 0x3262d44d344f34529038e1882)] ?_
  decide +kernel

theorem step11533 : Forces 13 101 8 [1,5,0,2,0,0,0,0,0,4,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step11534 : Forces 13 101 8 [1,5,7,2,0,0,0,0,0,4,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534d11ca40a51852882942),(1,p 0x19316a329a689e3148),(1,p 0x19316a269a279a2948)] ?_
  decide +kernel

theorem step11535 : Forces 13 101 8 [1,5,0,2,7,0,0,0,0,4,0,3] [] Required := by
  refine priced 10002 [(256,p 0xc98b5196554c8314418834618830c2),(513,p 0xc98b5195d544831439882c518828c2),(257,p 0xc98b51955344731439882c518828c2),(769,p 0x192d6a2689e318c)] ?_
  decide +kernel

end Pure13L101
