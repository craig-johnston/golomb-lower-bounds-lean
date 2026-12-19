import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31275 : Forces 13 101 9 [1,0,0,7,0,0,4,6,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step193565 : Forces 13 101 12 [1,8,0,7,0,0,4,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step282104 : Forces 13 101 13 [1,8,11,7,0,0,4,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step282105 : Forces 13 101 13 [1,8,11,7,12,0,4,6,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step365025 : Forces 13 101 14 [1,8,11,7,0,12,4,6,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step365026 : Forces 13 101 14 [1,8,11,7,13,12,4,6,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step365027 : Forces 13 101 14 [1,8,11,7,0,12,4,6,13,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step365028 : Forces 13 101 14 [1,8,11,7,0,12,4,6,0,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step282106 : Forces 13 101 13 [1,8,11,7,0,12,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step365025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365027⟩, step365028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282107 : Forces 13 101 13 [1,8,11,7,0,0,4,6,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step282108 : Forces 13 101 13 [1,8,11,7,0,0,4,6,0,12,2,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a07962948)] ?_
  decide +kernel

theorem step193566 : Forces 13 101 12 [1,8,11,7,0,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step282104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282105⟩, step282106⟩, True.intro⟩, True.intro⟩, step282107⟩, step282108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282109 : Forces 13 101 13 [1,8,0,7,11,0,4,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step365029 : Forces 13 101 14 [1,8,12,7,11,0,4,6,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step365030 : Forces 13 101 14 [1,8,12,7,11,13,4,6,0,0,2,3] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step365031 : Forces 13 101 14 [1,8,12,7,11,0,4,6,13,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step365032 : Forces 13 101 14 [1,8,12,7,11,0,4,6,0,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step282110 : Forces 13 101 13 [1,8,12,7,11,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step365029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365030⟩, True.intro⟩, True.intro⟩, step365031⟩, step365032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365033 : Forces 13 101 14 [1,8,0,7,11,12,4,6,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step365034 : Forces 13 101 14 [1,8,13,7,11,12,4,6,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step365035 : Forces 13 101 14 [1,8,0,7,11,12,4,6,13,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step365036 : Forces 13 101 14 [1,8,0,7,11,12,4,6,0,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step282111 : Forces 13 101 13 [1,8,0,7,11,12,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step365033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365035⟩, step365036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282112 : Forces 13 101 13 [1,8,0,7,11,0,4,6,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step365037 : Forces 13 101 14 [1,8,0,7,11,0,4,6,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step435795 : Forces 13 101 16 [1,8,13,7,11,0,4,6,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step445753 : Forces 13 101 17 [1,8,13,7,11,15,4,6,0,12,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step445754 : Forces 13 101 17 [1,8,13,7,11,15,4,6,16,12,2,3] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step435796 : Forces 13 101 16 [1,8,13,7,11,15,4,6,0,12,2,3] [] Required := by
  refine splitGap ?_ step445753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435797 : Forces 13 101 16 [1,8,13,7,11,0,4,6,15,12,2,3] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step412139 : Forces 13 101 15 [1,8,13,7,11,0,4,6,0,12,2,3] [] Required := by
  refine splitGap ?_ step435795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435796⟩, True.intro⟩, True.intro⟩, step435797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365038 : Forces 13 101 14 [1,8,13,7,11,0,4,6,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step412139
  decide +kernel

theorem step365039 : Forces 13 101 14 [1,8,0,7,11,13,4,6,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step365040 : Forces 13 101 14 [1,8,0,7,11,0,4,6,13,12,2,3] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step282113 : Forces 13 101 13 [1,8,0,7,11,0,4,6,0,12,2,3] [] Required := by
  refine splitGap ?_ step365037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365038⟩, True.intro⟩, True.intro⟩, step365039⟩, True.intro⟩, True.intro⟩, step365040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193567 : Forces 13 101 12 [1,8,0,7,11,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step282109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282110⟩, True.intro⟩, True.intro⟩, step282111⟩, True.intro⟩, True.intro⟩, step282112⟩, step282113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282114 : Forces 13 101 13 [1,8,0,7,0,11,4,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step282115 : Forces 13 101 13 [1,8,12,7,0,11,4,6,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step365041 : Forces 13 101 14 [1,8,0,7,12,11,4,6,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step365042 : Forces 13 101 14 [1,8,13,7,12,11,4,6,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step365043 : Forces 13 101 14 [1,8,0,7,12,11,4,6,13,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step365044 : Forces 13 101 14 [1,8,0,7,12,11,4,6,0,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step282116 : Forces 13 101 13 [1,8,0,7,12,11,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step365041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365043⟩, step365044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365045 : Forces 13 101 14 [1,8,0,7,0,11,4,6,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step365046 : Forces 13 101 14 [1,8,13,7,0,11,4,6,12,0,2,3] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step365047 : Forces 13 101 14 [1,8,0,7,13,11,4,6,12,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step365048 : Forces 13 101 14 [1,8,0,7,0,11,4,6,12,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step282117 : Forces 13 101 13 [1,8,0,7,0,11,4,6,12,0,2,3] [] Required := by
  refine splitGap ?_ step365045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365046⟩, True.intro⟩, step365047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282118 : Forces 13 101 13 [1,8,0,7,0,11,4,6,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step193568 : Forces 13 101 12 [1,8,0,7,0,11,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step282114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282115⟩, True.intro⟩, step282116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282117⟩, step282118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282119 : Forces 13 101 13 [1,8,0,7,0,0,4,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step282120 : Forces 13 101 13 [1,8,12,7,0,0,4,6,11,0,2,3] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step282121 : Forces 13 101 13 [1,8,0,7,12,0,4,6,11,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c8314418834518828c2)] ?_
  decide +kernel

theorem step365049 : Forces 13 101 14 [1,8,0,7,0,12,4,6,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step365050 : Forces 13 101 14 [1,8,13,7,0,12,4,6,11,0,2,3] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step365051 : Forces 13 101 14 [1,8,0,7,13,12,4,6,11,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step365052 : Forces 13 101 14 [1,8,0,7,0,12,4,6,11,13,2,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step282122 : Forces 13 101 13 [1,8,0,7,0,12,4,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step365049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365050⟩, True.intro⟩, step365051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282123 : Forces 13 101 13 [1,8,0,7,0,0,4,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step193569 : Forces 13 101 12 [1,8,0,7,0,0,4,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step282119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282120⟩, True.intro⟩, step282121⟩, step282122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282124 : Forces 13 101 13 [1,8,0,7,0,0,4,6,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step412140 : Forces 13 101 15 [1,8,12,7,0,0,4,6,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4d11ca40a51852882942),(1,p 0xc92940949c89e3148),(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step412141 : Forces 13 101 15 [1,8,12,7,14,0,4,6,0,11,2,3] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step435798 : Forces 13 101 16 [1,8,12,7,0,14,4,6,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step449566 : Forces 13 101 18 [1,8,12,7,15,14,4,6,0,11,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step449567 : Forces 13 101 18 [1,8,12,7,15,14,4,6,17,11,2,3] [] Required := by
  refine collision 4 7 8 12 33 ?_
  decide +kernel

theorem step445755 : Forces 13 101 17 [1,8,12,7,15,14,4,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step449566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435799 : Forces 13 101 16 [1,8,12,7,15,14,4,6,0,11,2,3] [] Required := by
  refine advance 9 12 ?_ step445755
  decide +kernel

theorem step435800 : Forces 13 101 16 [1,8,12,7,0,14,4,6,15,11,2,3] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step412142 : Forces 13 101 15 [1,8,12,7,0,14,4,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step435798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412143 : Forces 13 101 15 [1,8,12,7,0,0,4,6,14,11,2,3] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step365053 : Forces 13 101 14 [1,8,12,7,0,0,4,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step412140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412141⟩, step412142⟩, True.intro⟩, True.intro⟩, step412143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282125 : Forces 13 101 13 [1,8,12,7,0,0,4,6,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step365053
  decide +kernel

theorem step412144 : Forces 13 101 15 [1,8,0,7,12,0,4,6,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step435801 : Forces 13 101 16 [1,8,14,7,12,0,4,6,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435802 : Forces 13 101 16 [1,8,14,7,12,15,4,6,0,11,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step435803 : Forces 13 101 16 [1,8,14,7,12,0,4,6,15,11,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step412145 : Forces 13 101 15 [1,8,14,7,12,0,4,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step435801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435802⟩, True.intro⟩, True.intro⟩, step435803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412146 : Forces 13 101 15 [1,8,0,7,12,14,4,6,0,11,2,3] [] Required := by
  refine priced 13 [(1,p 0xc98940c49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step412147 : Forces 13 101 15 [1,8,0,7,12,0,4,6,14,11,2,3] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step365054 : Forces 13 101 14 [1,8,0,7,12,0,4,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step412144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412145⟩, True.intro⟩, True.intro⟩, step412146⟩, True.intro⟩, True.intro⟩, step412147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282126 : Forces 13 101 13 [1,8,0,7,12,0,4,6,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step365054
  decide +kernel

theorem step282127 : Forces 13 101 13 [1,8,0,7,0,12,4,6,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step282128 : Forces 13 101 13 [1,8,0,7,0,0,4,6,12,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step193570 : Forces 13 101 12 [1,8,0,7,0,0,4,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step282124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282125⟩, True.intro⟩, step282126⟩, step282127⟩, True.intro⟩, True.intro⟩, step282128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121394 : Forces 13 101 11 [1,8,0,7,0,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step193565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193566⟩, True.intro⟩, step193567⟩, step193568⟩, True.intro⟩, True.intro⟩, step193569⟩, step193570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66244 : Forces 13 101 10 [1,8,0,7,0,0,4,6,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step121394
  decide +kernel

theorem step31276 : Forces 13 101 9 [1,8,0,7,0,0,4,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66244
  decide +kernel

theorem step66245 : Forces 13 101 10 [1,0,8,7,0,0,4,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step66246 : Forces 13 101 10 [1,9,8,7,0,0,4,6,0,0,2,3] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step66247 : Forces 13 101 10 [1,0,8,7,9,0,4,6,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0624e4c831441881cc3162882),(333,p 0x653252812939118c5122082),(333,p 0x324a521cc60e1882),(667,p 0xa1082)] ?_
  decide +kernel

theorem step66248 : Forces 13 101 10 [1,0,8,7,0,9,4,6,0,0,2,3] [] Required := by
  refine priced 10005 [(556,p 0x1964c4a0624e25262241481ca3162882),(555,p 0x653252812938d14a4122082),(278,p 0x32992940d14a40e1882),(278,p 0xca64a5014a50e1882)] ?_
  decide +kernel

theorem step66249 : Forces 13 101 10 [1,0,8,7,0,0,4,6,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step66250 : Forces 13 101 10 [1,0,8,7,0,0,4,6,0,9,2,3] [] Required := by
  refine priced 10001 [(508,p 0xc98940c49c9a241481ca3162882),(429,p 0xc94940949c89a294814a3122082),(391,p 0x4a523cb14a40e1882),(508,p 0xf14a50a1082),(391,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step31277 : Forces 13 101 9 [1,0,8,7,0,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step66245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66246⟩, True.intro⟩, True.intro⟩, step66247⟩, step66248⟩, True.intro⟩, True.intro⟩, step66249⟩, step66250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31278 : Forces 13 101 9 [1,0,0,7,8,0,4,6,0,0,2,3] [] Required := by
  refine priced 50 [(2,p 0x32c98940c49c99062883107962882),(2,p 0x32c98940b49c99062883107962882),(2,p 0x16a50631838a1082),(4,p 0x38a1082),(3,p 0xa1082)] ?_
  decide +kernel

theorem step66251 : Forces 13 101 10 [1,0,0,7,0,8,4,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step66252 : Forces 13 101 10 [1,9,0,7,0,8,4,6,0,0,2,3] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step66253 : Forces 13 101 10 [1,0,9,7,0,8,4,6,0,0,2,3] [] Required := by
  refine priced 10007 [(455,p 0x1964c4a0624e2d2626414820a31a3082),(303,p 0x653252812938d14a4122082),(227,p 0x32992940d14a40e1882),(682,p 0xca64a5014a50e1882)] ?_
  decide +kernel

theorem step66254 : Forces 13 101 10 [1,0,0,7,9,8,4,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step66255 : Forces 13 101 10 [1,0,0,7,0,8,4,6,9,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step66256 : Forces 13 101 10 [1,0,0,7,0,8,4,6,0,9,2,3] [] Required := by
  refine priced 10006 [(385,p 0xc98940c49c624c4472906922082),(3269,p 0x12948629438a1082),(577,p 0x94a438a1082)] ?_
  decide +kernel

theorem step31279 : Forces 13 101 9 [1,0,0,7,0,8,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step66251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66252⟩, step66253⟩, True.intro⟩, step66254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66255⟩, step66256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31280 : Forces 13 101 9 [1,0,0,7,0,0,4,6,8,0,2,3] [] Required := by
  refine priced 9998 [(278,p 0x326292314818a3934c82907962882),(555,p 0x326292314818a3934472906962882),(834,p 0x631838a1082),(555,p 0x38a1082)] ?_
  decide +kernel

theorem step31281 : Forces 13 101 9 [1,0,0,7,0,0,4,6,0,8,2,3] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step14196 : Forces 13 101 8 [1,0,0,7,0,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step31275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31276⟩, step31277⟩, True.intro⟩, step31278⟩, step31279⟩, True.intro⟩, True.intro⟩, step31280⟩, step31281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31282 : Forces 13 101 9 [1,0,0,0,7,0,4,6,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step193571 : Forces 13 101 12 [1,8,0,0,7,0,4,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step282129 : Forces 13 101 13 [1,8,11,0,7,0,4,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step282130 : Forces 13 101 13 [1,8,11,12,7,0,4,6,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step282131 : Forces 13 101 13 [1,8,11,0,7,12,4,6,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step282132 : Forces 13 101 13 [1,8,11,0,7,0,4,6,12,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c931488c41852082902)] ?_
  decide +kernel

theorem step365055 : Forces 13 101 14 [1,8,11,0,7,0,4,6,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step365056 : Forces 13 101 14 [1,8,11,13,7,0,4,6,0,12,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step365057 : Forces 13 101 14 [1,8,11,0,7,13,4,6,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step365058 : Forces 13 101 14 [1,8,11,0,7,0,4,6,13,12,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step282133 : Forces 13 101 13 [1,8,11,0,7,0,4,6,0,12,2,3] [] Required := by
  refine splitGap ?_ step365055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365056⟩, True.intro⟩, step365057⟩, True.intro⟩, True.intro⟩, step365058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193572 : Forces 13 101 12 [1,8,11,0,7,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step282129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282130⟩, True.intro⟩, step282131⟩, True.intro⟩, True.intro⟩, step282132⟩, step282133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282134 : Forces 13 101 13 [1,8,0,11,7,0,4,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step365059 : Forces 13 101 14 [1,8,12,11,7,0,4,6,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step365060 : Forces 13 101 14 [1,8,12,11,7,13,4,6,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step365061 : Forces 13 101 14 [1,8,12,11,7,0,4,6,13,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step365062 : Forces 13 101 14 [1,8,12,11,7,0,4,6,0,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step282135 : Forces 13 101 13 [1,8,12,11,7,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step365059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365060⟩, True.intro⟩, True.intro⟩, step365061⟩, step365062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365063 : Forces 13 101 14 [1,8,0,11,7,12,4,6,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step365064 : Forces 13 101 14 [1,8,13,11,7,12,4,6,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step365065 : Forces 13 101 14 [1,8,0,11,7,12,4,6,13,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step365066 : Forces 13 101 14 [1,8,0,11,7,12,4,6,0,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step282136 : Forces 13 101 13 [1,8,0,11,7,12,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step365063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365065⟩, step365066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282137 : Forces 13 101 13 [1,8,0,11,7,0,4,6,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step365067 : Forces 13 101 14 [1,8,0,11,7,0,4,6,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step435804 : Forces 13 101 16 [1,8,13,11,7,0,4,6,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435805 : Forces 13 101 16 [1,8,13,11,7,15,4,6,0,12,2,3] [] Required := by
  refine collision 1 4 4 8 32 ?_
  decide +kernel

theorem step435806 : Forces 13 101 16 [1,8,13,11,7,0,4,6,15,12,2,3] [] Required := by
  refine collision 1 4 8 12 32 ?_
  decide +kernel

theorem step412148 : Forces 13 101 15 [1,8,13,11,7,0,4,6,0,12,2,3] [] Required := by
  refine splitGap ?_ step435804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435805⟩, True.intro⟩, True.intro⟩, step435806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365068 : Forces 13 101 14 [1,8,13,11,7,0,4,6,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step412148
  decide +kernel

theorem step365069 : Forces 13 101 14 [1,8,0,11,7,13,4,6,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step365070 : Forces 13 101 14 [1,8,0,11,7,0,4,6,13,12,2,3] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step282138 : Forces 13 101 13 [1,8,0,11,7,0,4,6,0,12,2,3] [] Required := by
  refine splitGap ?_ step365067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365068⟩, True.intro⟩, True.intro⟩, step365069⟩, True.intro⟩, True.intro⟩, step365070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193573 : Forces 13 101 12 [1,8,0,11,7,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step282134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282135⟩, True.intro⟩, True.intro⟩, step282136⟩, True.intro⟩, True.intro⟩, step282137⟩, step282138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193574 : Forces 13 101 12 [1,8,0,0,7,11,4,6,0,0,2,3] [] Required := by
  refine priced 9999 [(476,p 0x1964c4a0624e25261292913c518828c2),(476,p 0x653252812938b24318818c2),(953,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step193575 : Forces 13 101 12 [1,8,0,0,7,0,4,6,11,0,2,3] [] Required := by
  refine priced 9998 [(606,p 0x19314918a40c51c99262913c518828c2),(76,p 0x19314918a40c51c992628f2c518828c2),(76,p 0x19314918a40c51c990628f2c518828c2),(75,p 0x19314918a40c51c990628f2c418820c2)] ?_
  decide +kernel

theorem step282139 : Forces 13 101 13 [1,8,0,0,7,0,4,6,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step412149 : Forces 13 101 15 [1,8,12,0,7,0,4,6,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step412150 : Forces 13 101 15 [1,8,12,14,7,0,4,6,0,11,2,3] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step412151 : Forces 13 101 15 [1,8,12,0,7,14,4,6,0,11,2,3] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step412152 : Forces 13 101 15 [1,8,12,0,7,0,4,6,14,11,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step365071 : Forces 13 101 14 [1,8,12,0,7,0,4,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step412149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412150⟩, True.intro⟩, step412151⟩, True.intro⟩, True.intro⟩, step412152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282140 : Forces 13 101 13 [1,8,12,0,7,0,4,6,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step365071
  decide +kernel

theorem step412153 : Forces 13 101 15 [1,8,0,12,7,0,4,6,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step435807 : Forces 13 101 16 [1,8,14,12,7,0,4,6,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435808 : Forces 13 101 16 [1,8,14,12,7,15,4,6,0,11,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step435809 : Forces 13 101 16 [1,8,14,12,7,0,4,6,15,11,2,3] [] Required := by
  refine collision 2 4 8 10 26 ?_
  decide +kernel

theorem step412154 : Forces 13 101 15 [1,8,14,12,7,0,4,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step435807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435808⟩, True.intro⟩, True.intro⟩, step435809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412155 : Forces 13 101 15 [1,8,0,12,7,14,4,6,0,11,2,3] [] Required := by
  refine priced 13 [(1,p 0xc98940c49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step412156 : Forces 13 101 15 [1,8,0,12,7,0,4,6,14,11,2,3] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step365072 : Forces 13 101 14 [1,8,0,12,7,0,4,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step412153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412154⟩, True.intro⟩, True.intro⟩, step412155⟩, True.intro⟩, True.intro⟩, step412156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282141 : Forces 13 101 13 [1,8,0,12,7,0,4,6,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step365072
  decide +kernel

theorem step282142 : Forces 13 101 13 [1,8,0,0,7,12,4,6,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step282143 : Forces 13 101 13 [1,8,0,0,7,0,4,6,12,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step193576 : Forces 13 101 12 [1,8,0,0,7,0,4,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step282139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282140⟩, step282141⟩, True.intro⟩, step282142⟩, True.intro⟩, True.intro⟩, step282143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121395 : Forces 13 101 11 [1,8,0,0,7,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step193571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193572⟩, step193573⟩, True.intro⟩, step193574⟩, True.intro⟩, True.intro⟩, step193575⟩, step193576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66257 : Forces 13 101 10 [1,8,0,0,7,0,4,6,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step121395
  decide +kernel

theorem step31283 : Forces 13 101 9 [1,8,0,0,7,0,4,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66257
  decide +kernel

theorem step66258 : Forces 13 101 10 [1,0,8,0,7,0,4,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step66259 : Forces 13 101 10 [1,9,8,0,7,0,4,6,0,0,2,3] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step66260 : Forces 13 101 10 [1,0,8,9,7,0,4,6,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0624e4c831441881cc3162882),(666,p 0x32992940f18c50e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step66261 : Forces 13 101 10 [1,0,8,0,7,9,4,6,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step66262 : Forces 13 101 10 [1,0,8,0,7,0,4,6,9,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step66263 : Forces 13 101 10 [1,0,8,0,7,0,4,6,0,9,2,3] [] Required := by
  refine priced 9999 [(385,p 0xc98940c49c99062911c83162882),(384,p 0xc98940c49c990628f1483162882),(1154,p 0x318c10840a1082),(769,p 0x18c60a1082)] ?_
  decide +kernel

theorem step31284 : Forces 13 101 9 [1,0,8,0,7,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step66258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66259⟩, True.intro⟩, step66260⟩, True.intro⟩, step66261⟩, True.intro⟩, True.intro⟩, step66262⟩, step66263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31285 : Forces 13 101 9 [1,0,0,8,7,0,4,6,0,0,2,3] [] Required := by
  refine priced 50 [(2,p 0x32c98940c49c99062883107962882),(2,p 0x32c98940b49c99062883107962882),(2,p 0x16a50631838a1082),(4,p 0x38a1082),(3,p 0xa1082)] ?_
  decide +kernel

theorem step31286 : Forces 13 101 9 [1,0,0,0,7,8,4,6,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step31287 : Forces 13 101 9 [1,0,0,0,7,0,4,6,8,0,2,3] [] Required := by
  refine priced 9997 [(476,p 0x326292314818a39324c51e6962882),(476,p 0x19314918a41320c51e5962882),(238,p 0x34631438a1082),(715,p 0x38a1082)] ?_
  decide +kernel

theorem step31288 : Forces 13 101 9 [1,0,0,0,7,0,4,6,0,8,2,3] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step14197 : Forces 13 101 8 [1,0,0,0,7,0,4,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step31282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31283⟩, step31284⟩, step31285⟩, True.intro⟩, step31286⟩, True.intro⟩, True.intro⟩, step31287⟩, step31288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14198 : Forces 13 101 8 [1,0,0,0,0,7,4,6,0,0,2,3] [] Required := by
  refine priced 250 [(7,p 0x659312818938c4989a289a3082),(4,p 0x659312818938c4989a27962882),(12,p 0x32992940949c79648e1882),(5,p 0x194c94a069248e1882),(17,p 0x5c94a459238a1082),(23,p 0x1238a1082)] ?_
  decide +kernel

theorem step14199 : Forces 13 101 8 [1,0,0,0,0,0,4,6,7,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x64c524629031472699e5962882),(166,p 0x64c524629031472699e5922082),(334,p 0x2259248e1882),(333,p 0x1e59238e1882),(500,p 0x59238a1082)] ?_
  decide +kernel

theorem step14200 : Forces 13 101 8 [1,0,0,0,0,0,4,6,0,7,2,3] [] Required := by
  refine priced 10001 [(179,p 0x3262503127329a27962882),(535,p 0x32625031272689e5962882),(774,p 0x2259238a1082),(1369,p 0x59238a1082)] ?_
  decide +kernel

theorem step14201 : Forces 13 101 8 [1,0,0,0,0,0,4,0,6,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xc98a49925072689e5962882),(1,p 0xc98a49325072279a4922082),(1,p 0x18a51321071e69638e1882)] ?_
  decide +kernel

end Pure13L101
