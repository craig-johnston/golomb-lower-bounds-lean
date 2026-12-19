import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4766 : Forces 13 101 7 [1,0,0,2,0,0,0,0,0,4,5,3] [6] Required := by
  refine priced 18 [(1,p 0x6594d34472905962882),(1,p 0x6534d13c62904922082),(1,p 0x4d344f34529038e1882)] ?_
  decide +kernel

theorem step4767 : Forces 13 101 7 [1,6,0,2,0,0,0,0,0,4,5,3] [] Required := by
  refine priced 9998 [(588,p 0x32ca689e394834518828c2),(588,p 0x32aa289a31482c418820c2),(589,p 0x2a89e6962948),(1764,p 0x89e318c),(1177,p 0x39ce)] ?_
  decide +kernel

theorem step4768 : Forces 13 101 7 [1,0,6,2,0,0,0,0,0,4,5,3] [] Required := by
  refine collision 2 4 10 12 8 ?_
  decide +kernel

theorem step4769 : Forces 13 101 7 [1,0,0,2,6,0,0,0,0,4,5,3] [] Required := by
  refine collision 3 5 10 12 8 ?_
  decide +kernel

theorem step4770 : Forces 13 101 7 [1,0,0,2,0,6,0,0,0,4,5,3] [] Required := by
  refine priced 10001 [(197,p 0x32cae51cc4482906962882),(66,p 0x32caa49cc4482906962882),(132,p 0x32ca641cc3c72905922082),(394,p 0x32aa241cc3c72905922082),(527,p 0x32aa241cc3c62905922082),(789,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step4771 : Forces 13 101 7 [1,0,0,2,0,0,6,0,0,4,5,3] [] Required := by
  refine priced 10000 [(556,p 0x32b9483913c72905922082),(555,p 0x32a9283913c72905922082),(1111,p 0x26890838f2c529048a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step4772 : Forces 13 101 7 [1,0,0,2,0,0,0,6,0,4,5,3] [] Required := by
  refine priced 10000 [(429,p 0x3262505d34482906962882),(142,p 0x3262505514482906962882),(572,p 0x3252504513462905922082),(143,p 0x44d2c529048a1082),(857,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step4773 : Forces 13 101 7 [1,0,0,2,0,0,0,0,6,4,5,3] [] Required := by
  refine priced 9 [(1,p 0x1954f3c72905922082),(1,p 0x113cf2c529048a1082)] ?_
  decide +kernel

theorem step1711 : Forces 13 101 6 [1,0,0,2,0,0,0,0,0,4,5,3] [] Required := by
  refine splitGap ?_ step4766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4767⟩, step4768⟩, True.intro⟩, step4769⟩, step4770⟩, step4771⟩, step4772⟩, step4773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1712 : Forces 13 101 6 [1,0,0,2,0,0,0,0,0,0,4,3] [5] Required := by
  refine priced 18 [(1,p 0x196594d34472905962882),(1,p 0x196534d13c62904922082),(1,p 0x194d344f34529038e1882)] ?_
  decide +kernel

theorem step25481 : Forces 13 101 9 [1,5,0,2,0,0,0,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step25482 : Forces 13 101 9 [1,5,8,2,0,0,0,0,0,0,4,3] [] Required := by
  refine priced 3 [(1,p 0xca69a279a2948)] ?_
  decide +kernel

theorem step25483 : Forces 13 101 9 [1,5,0,2,8,0,0,0,0,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x6595d344831439882c518828c2),(1,p 0xaa689e318c)] ?_
  decide +kernel

theorem step56353 : Forces 13 101 10 [1,5,0,2,0,8,0,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step56354 : Forces 13 101 10 [1,5,9,2,0,8,0,0,0,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step56355 : Forces 13 101 10 [1,5,0,2,9,8,0,0,0,0,4,3] [] Required := by
  refine priced 9997 [(392,p 0x32cb2992730839441c834618830c2),(392,p 0x32cae990730739439c834518828c2),(196,p 0x32ca6890730739439c82c418820c2),(1961,p 0x2a9a239ce),(196,p 0x294a2239ce)] ?_
  decide +kernel

theorem step108295 : Forces 13 101 11 [1,5,0,2,0,8,9,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step108296 : Forces 13 101 11 [1,5,10,2,0,8,9,0,0,0,4,3] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step174714 : Forces 13 101 12 [1,5,0,2,10,8,9,0,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step174715 : Forces 13 101 12 [1,5,11,2,10,8,9,0,0,0,4,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step174716 : Forces 13 101 12 [1,5,0,2,10,8,9,11,0,0,4,3] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step353277 : Forces 13 101 14 [1,5,0,2,10,8,9,0,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step353278 : Forces 13 101 14 [1,5,13,2,10,8,9,0,11,0,4,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step405976 : Forces 13 101 15 [1,5,0,2,10,8,9,13,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405977 : Forces 13 101 15 [1,5,14,2,10,8,9,13,11,0,4,3] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step405978 : Forces 13 101 15 [1,5,0,2,10,8,9,13,11,14,4,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step353279 : Forces 13 101 14 [1,5,0,2,10,8,9,13,11,0,4,3] [] Required := by
  refine splitGap ?_ step405976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353280 : Forces 13 101 14 [1,5,0,2,10,8,9,0,11,13,4,3] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step262793 : Forces 13 101 13 [1,5,0,2,10,8,9,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step353277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353279⟩, True.intro⟩, step353280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174717 : Forces 13 101 12 [1,5,0,2,10,8,9,0,11,0,4,3] [] Required := by
  refine advance 3 5 ?_ step262793
  decide +kernel

theorem step174718 : Forces 13 101 12 [1,5,0,2,10,8,9,0,0,11,4,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step108297 : Forces 13 101 11 [1,5,0,2,10,8,9,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step174714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174716⟩, step174717⟩, step174718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174719 : Forces 13 101 12 [1,5,0,2,0,8,9,10,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174720 : Forces 13 101 12 [1,5,11,2,0,8,9,10,0,0,4,3] [] Required := by
  refine collision 0 4 6 8 19 ?_
  decide +kernel

theorem step174721 : Forces 13 101 12 [1,5,0,2,11,8,9,10,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step262794 : Forces 13 101 13 [1,5,0,2,0,8,9,10,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262795 : Forces 13 101 13 [1,5,12,2,0,8,9,10,11,0,4,3] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step353281 : Forces 13 101 14 [1,5,0,2,12,8,9,10,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step353282 : Forces 13 101 14 [1,5,13,2,12,8,9,10,11,0,4,3] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step353283 : Forces 13 101 14 [1,5,0,2,12,8,9,10,11,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step262796 : Forces 13 101 13 [1,5,0,2,12,8,9,10,11,0,4,3] [] Required := by
  refine splitGap ?_ step353281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262797 : Forces 13 101 13 [1,5,0,2,0,8,9,10,11,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step174722 : Forces 13 101 12 [1,5,0,2,0,8,9,10,11,0,4,3] [] Required := by
  refine splitGap ?_ step262794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262795⟩, True.intro⟩, step262796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262798 : Forces 13 101 13 [1,5,0,2,0,8,9,10,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262799 : Forces 13 101 13 [1,5,12,2,0,8,9,10,0,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step353284 : Forces 13 101 14 [1,5,0,2,12,8,9,10,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step353285 : Forces 13 101 14 [1,5,13,2,12,8,9,10,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step353286 : Forces 13 101 14 [1,5,0,2,12,8,9,10,13,11,4,3] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step262800 : Forces 13 101 13 [1,5,0,2,12,8,9,10,0,11,4,3] [] Required := by
  refine splitGap ?_ step353284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262801 : Forces 13 101 13 [1,5,0,2,0,8,9,10,12,11,4,3] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step174723 : Forces 13 101 12 [1,5,0,2,0,8,9,10,0,11,4,3] [] Required := by
  refine splitGap ?_ step262798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262799⟩, True.intro⟩, step262800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108298 : Forces 13 101 11 [1,5,0,2,0,8,9,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step174719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174720⟩, True.intro⟩, step174721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174722⟩, step174723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174724 : Forces 13 101 12 [1,5,0,2,0,8,9,0,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step174725 : Forces 13 101 12 [1,5,11,2,0,8,9,0,10,0,4,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step262802 : Forces 13 101 13 [1,5,0,2,11,8,9,0,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step262803 : Forces 13 101 13 [1,5,12,2,11,8,9,0,10,0,4,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step262804 : Forces 13 101 13 [1,5,0,2,11,8,9,12,10,0,4,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step262805 : Forces 13 101 13 [1,5,0,2,11,8,9,0,10,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step174726 : Forces 13 101 12 [1,5,0,2,11,8,9,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step262802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262804⟩, True.intro⟩, step262805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262806 : Forces 13 101 13 [1,5,0,2,0,8,9,11,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262807 : Forces 13 101 13 [1,5,12,2,0,8,9,11,10,0,4,3] [] Required := by
  refine collision 0 4 6 8 20 ?_
  decide +kernel

theorem step262808 : Forces 13 101 13 [1,5,0,2,12,8,9,11,10,0,4,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step353287 : Forces 13 101 14 [1,5,0,2,0,8,9,11,10,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step353288 : Forces 13 101 14 [1,5,13,2,0,8,9,11,10,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step353289 : Forces 13 101 14 [1,5,0,2,13,8,9,11,10,12,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step262809 : Forces 13 101 13 [1,5,0,2,0,8,9,11,10,12,4,3] [] Required := by
  refine splitGap ?_ step353287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353288⟩, True.intro⟩, step353289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174727 : Forces 13 101 12 [1,5,0,2,0,8,9,11,10,0,4,3] [] Required := by
  refine splitGap ?_ step262806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262807⟩, True.intro⟩, step262808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262810 : Forces 13 101 13 [1,5,0,2,0,8,9,0,10,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step262811 : Forces 13 101 13 [1,5,12,2,0,8,9,0,10,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step353290 : Forces 13 101 14 [1,5,0,2,12,8,9,0,10,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step353291 : Forces 13 101 14 [1,5,13,2,12,8,9,0,10,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step353292 : Forces 13 101 14 [1,5,0,2,12,8,9,13,10,11,4,3] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step262812 : Forces 13 101 13 [1,5,0,2,12,8,9,0,10,11,4,3] [] Required := by
  refine splitGap ?_ step353290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262813 : Forces 13 101 13 [1,5,0,2,0,8,9,12,10,11,4,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step174728 : Forces 13 101 12 [1,5,0,2,0,8,9,0,10,11,4,3] [] Required := by
  refine splitGap ?_ step262810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262811⟩, True.intro⟩, step262812⟩, True.intro⟩, True.intro⟩, step262813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108299 : Forces 13 101 11 [1,5,0,2,0,8,9,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step174724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174725⟩, True.intro⟩, step174726⟩, True.intro⟩, True.intro⟩, step174727⟩, True.intro⟩, step174728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108300 : Forces 13 101 11 [1,5,0,2,0,8,9,0,0,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step56356 : Forces 13 101 10 [1,5,0,2,0,8,9,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step108295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108296⟩, True.intro⟩, step108297⟩, True.intro⟩, True.intro⟩, step108298⟩, step108299⟩, step108300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108301 : Forces 13 101 11 [1,5,0,2,0,8,0,9,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108302 : Forces 13 101 11 [1,5,10,2,0,8,0,9,0,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x6592d282641cc3462902946),(3,p 0x65525282241cc3462902946)] ?_
  decide +kernel

theorem step174729 : Forces 13 101 12 [1,5,0,2,10,8,0,9,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step174730 : Forces 13 101 12 [1,5,11,2,10,8,0,9,0,0,4,3] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step174731 : Forces 13 101 12 [1,5,0,2,10,8,11,9,0,0,4,3] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step174732 : Forces 13 101 12 [1,5,0,2,10,8,0,9,11,0,4,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step174733 : Forces 13 101 12 [1,5,0,2,10,8,0,9,0,11,4,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step108303 : Forces 13 101 11 [1,5,0,2,10,8,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step174729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174731⟩, True.intro⟩, step174732⟩, step174733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174734 : Forces 13 101 12 [1,5,0,2,0,8,10,9,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174735 : Forces 13 101 12 [1,5,11,2,0,8,10,9,0,0,4,3] [] Required := by
  refine collision 0 4 6 8 19 ?_
  decide +kernel

theorem step174736 : Forces 13 101 12 [1,5,0,2,11,8,10,9,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step262814 : Forces 13 101 13 [1,5,0,2,0,8,10,9,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262815 : Forces 13 101 13 [1,5,12,2,0,8,10,9,11,0,4,3] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step262816 : Forces 13 101 13 [1,5,0,2,12,8,10,9,11,0,4,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step262817 : Forces 13 101 13 [1,5,0,2,0,8,10,9,11,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step174737 : Forces 13 101 12 [1,5,0,2,0,8,10,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step262814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262815⟩, True.intro⟩, step262816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174738 : Forces 13 101 12 [1,5,0,2,0,8,10,9,0,11,4,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step108304 : Forces 13 101 11 [1,5,0,2,0,8,10,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step174734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174735⟩, True.intro⟩, step174736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174737⟩, step174738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174739 : Forces 13 101 12 [1,5,0,2,0,8,0,9,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174740 : Forces 13 101 12 [1,5,11,2,0,8,0,9,10,0,4,3] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step174741 : Forces 13 101 12 [1,5,0,2,11,8,0,9,10,0,4,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step174742 : Forces 13 101 12 [1,5,0,2,0,8,11,9,10,0,4,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step262818 : Forces 13 101 13 [1,5,0,2,0,8,0,9,10,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262819 : Forces 13 101 13 [1,5,12,2,0,8,0,9,10,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step353293 : Forces 13 101 14 [1,5,0,2,12,8,0,9,10,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step353294 : Forces 13 101 14 [1,5,13,2,12,8,0,9,10,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step353295 : Forces 13 101 14 [1,5,0,2,12,8,13,9,10,11,4,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step262820 : Forces 13 101 13 [1,5,0,2,12,8,0,9,10,11,4,3] [] Required := by
  refine splitGap ?_ step353293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262821 : Forces 13 101 13 [1,5,0,2,0,8,12,9,10,11,4,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step174743 : Forces 13 101 12 [1,5,0,2,0,8,0,9,10,11,4,3] [] Required := by
  refine splitGap ?_ step262818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262819⟩, True.intro⟩, step262820⟩, True.intro⟩, step262821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108305 : Forces 13 101 11 [1,5,0,2,0,8,0,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step174739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174740⟩, True.intro⟩, step174741⟩, True.intro⟩, step174742⟩, True.intro⟩, True.intro⟩, step174743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174744 : Forces 13 101 12 [1,5,0,2,0,8,0,9,0,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174745 : Forces 13 101 12 [1,5,11,2,0,8,0,9,0,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step262822 : Forces 13 101 13 [1,5,0,2,11,8,0,9,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step262823 : Forces 13 101 13 [1,5,12,2,11,8,0,9,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step262824 : Forces 13 101 13 [1,5,0,2,11,8,12,9,0,10,4,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step262825 : Forces 13 101 13 [1,5,0,2,11,8,0,9,12,10,4,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step174746 : Forces 13 101 12 [1,5,0,2,11,8,0,9,0,10,4,3] [] Required := by
  refine splitGap ?_ step262822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262824⟩, True.intro⟩, step262825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262826 : Forces 13 101 13 [1,5,0,2,0,8,11,9,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262827 : Forces 13 101 13 [1,5,12,2,0,8,11,9,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step262828 : Forces 13 101 13 [1,5,0,2,12,8,11,9,0,10,4,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step353296 : Forces 13 101 14 [1,5,0,2,0,8,11,9,12,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step353297 : Forces 13 101 14 [1,5,13,2,0,8,11,9,12,10,4,3] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step353298 : Forces 13 101 14 [1,5,0,2,13,8,11,9,12,10,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step262829 : Forces 13 101 13 [1,5,0,2,0,8,11,9,12,10,4,3] [] Required := by
  refine splitGap ?_ step353296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353297⟩, True.intro⟩, step353298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174747 : Forces 13 101 12 [1,5,0,2,0,8,11,9,0,10,4,3] [] Required := by
  refine splitGap ?_ step262826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262827⟩, True.intro⟩, step262828⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262830 : Forces 13 101 13 [1,5,0,2,0,8,0,9,11,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262831 : Forces 13 101 13 [1,5,12,2,0,8,0,9,11,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step262832 : Forces 13 101 13 [1,5,0,2,12,8,0,9,11,10,4,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step262833 : Forces 13 101 13 [1,5,0,2,0,8,12,9,11,10,4,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step174748 : Forces 13 101 12 [1,5,0,2,0,8,0,9,11,10,4,3] [] Required := by
  refine splitGap ?_ step262830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262831⟩, True.intro⟩, step262832⟩, True.intro⟩, step262833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108306 : Forces 13 101 11 [1,5,0,2,0,8,0,9,0,10,4,3] [] Required := by
  refine splitGap ?_ step174744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174745⟩, True.intro⟩, step174746⟩, True.intro⟩, step174747⟩, True.intro⟩, step174748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56357 : Forces 13 101 10 [1,5,0,2,0,8,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step108301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108302⟩, True.intro⟩, step108303⟩, True.intro⟩, step108304⟩, True.intro⟩, step108305⟩, step108306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108307 : Forces 13 101 11 [1,5,0,2,0,8,0,0,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108308 : Forces 13 101 11 [1,5,10,2,0,8,0,0,9,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step174749 : Forces 13 101 12 [1,5,0,2,10,8,0,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step174750 : Forces 13 101 12 [1,5,11,2,10,8,0,0,9,0,4,3] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step353299 : Forces 13 101 14 [1,5,0,2,10,8,11,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step353300 : Forces 13 101 14 [1,5,13,2,10,8,11,0,9,0,4,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step405979 : Forces 13 101 15 [1,5,0,2,10,8,11,13,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405980 : Forces 13 101 15 [1,5,14,2,10,8,11,13,9,0,4,3] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step405981 : Forces 13 101 15 [1,5,0,2,10,8,11,13,9,14,4,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step353301 : Forces 13 101 14 [1,5,0,2,10,8,11,13,9,0,4,3] [] Required := by
  refine splitGap ?_ step405979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353302 : Forces 13 101 14 [1,5,0,2,10,8,11,0,9,13,4,3] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step262834 : Forces 13 101 13 [1,5,0,2,10,8,11,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step353299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353301⟩, True.intro⟩, step353302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174751 : Forces 13 101 12 [1,5,0,2,10,8,11,0,9,0,4,3] [] Required := by
  refine advance 3 5 ?_ step262834
  decide +kernel

theorem step174752 : Forces 13 101 12 [1,5,0,2,10,8,0,11,9,0,4,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step174753 : Forces 13 101 12 [1,5,0,2,10,8,0,0,9,11,4,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step108309 : Forces 13 101 11 [1,5,0,2,10,8,0,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step174749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174751⟩, step174752⟩, True.intro⟩, step174753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174754 : Forces 13 101 12 [1,5,0,2,0,8,10,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step174755 : Forces 13 101 12 [1,5,11,2,0,8,10,0,9,0,4,3] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step262835 : Forces 13 101 13 [1,5,0,2,11,8,10,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step262836 : Forces 13 101 13 [1,5,12,2,11,8,10,0,9,0,4,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step262837 : Forces 13 101 13 [1,5,0,2,11,8,10,12,9,0,4,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step262838 : Forces 13 101 13 [1,5,0,2,11,8,10,0,9,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step174756 : Forces 13 101 12 [1,5,0,2,11,8,10,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step262835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262837⟩, True.intro⟩, step262838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262839 : Forces 13 101 13 [1,5,0,2,0,8,10,11,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262840 : Forces 13 101 13 [1,5,12,2,0,8,10,11,9,0,4,3] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step262841 : Forces 13 101 13 [1,5,0,2,12,8,10,11,9,0,4,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step262842 : Forces 13 101 13 [1,5,0,2,0,8,10,11,9,12,4,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step174757 : Forces 13 101 12 [1,5,0,2,0,8,10,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step262839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262840⟩, True.intro⟩, step262841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174758 : Forces 13 101 12 [1,5,0,2,0,8,10,0,9,11,4,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step108310 : Forces 13 101 11 [1,5,0,2,0,8,10,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step174754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174755⟩, True.intro⟩, step174756⟩, True.intro⟩, True.intro⟩, step174757⟩, True.intro⟩, step174758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174759 : Forces 13 101 12 [1,5,0,2,0,8,0,10,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174760 : Forces 13 101 12 [1,5,11,2,0,8,0,10,9,0,4,3] [] Required := by
  refine collision 0 4 7 9 19 ?_
  decide +kernel

theorem step174761 : Forces 13 101 12 [1,5,0,2,11,8,0,10,9,0,4,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step174762 : Forces 13 101 12 [1,5,0,2,0,8,11,10,9,0,4,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step262843 : Forces 13 101 13 [1,5,0,2,0,8,0,10,9,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262844 : Forces 13 101 13 [1,5,12,2,0,8,0,10,9,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step262845 : Forces 13 101 13 [1,5,0,2,12,8,0,10,9,11,4,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step262846 : Forces 13 101 13 [1,5,0,2,0,8,12,10,9,11,4,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step174763 : Forces 13 101 12 [1,5,0,2,0,8,0,10,9,11,4,3] [] Required := by
  refine splitGap ?_ step262843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262844⟩, True.intro⟩, step262845⟩, True.intro⟩, step262846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108311 : Forces 13 101 11 [1,5,0,2,0,8,0,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step174759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174760⟩, True.intro⟩, step174761⟩, True.intro⟩, step174762⟩, True.intro⟩, True.intro⟩, step174763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174764 : Forces 13 101 12 [1,5,0,2,0,8,0,0,9,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174765 : Forces 13 101 12 [1,5,11,2,0,8,0,0,9,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step174766 : Forces 13 101 12 [1,5,0,2,11,8,0,0,9,10,4,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step174767 : Forces 13 101 12 [1,5,0,2,0,8,11,0,9,10,4,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step262847 : Forces 13 101 13 [1,5,0,2,0,8,0,11,9,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262848 : Forces 13 101 13 [1,5,12,2,0,8,0,11,9,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step262849 : Forces 13 101 13 [1,5,0,2,12,8,0,11,9,10,4,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step262850 : Forces 13 101 13 [1,5,0,2,0,8,12,11,9,10,4,3] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step174768 : Forces 13 101 12 [1,5,0,2,0,8,0,11,9,10,4,3] [] Required := by
  refine splitGap ?_ step262847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262848⟩, True.intro⟩, step262849⟩, True.intro⟩, step262850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108312 : Forces 13 101 11 [1,5,0,2,0,8,0,0,9,10,4,3] [] Required := by
  refine splitGap ?_ step174764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174765⟩, True.intro⟩, step174766⟩, True.intro⟩, step174767⟩, step174768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56358 : Forces 13 101 10 [1,5,0,2,0,8,0,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step108307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108308⟩, True.intro⟩, step108309⟩, True.intro⟩, step108310⟩, step108311⟩, True.intro⟩, step108312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108313 : Forces 13 101 11 [1,5,0,2,0,8,0,0,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108314 : Forces 13 101 11 [1,5,10,2,0,8,0,0,0,9,4,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step108315 : Forces 13 101 11 [1,5,0,2,10,8,0,0,0,9,4,3] [] Required := by
  refine priced 9 [(1,p 0xcaa890730739439c82c518828c2),(3,p 0x9a239ce)] ?_
  decide +kernel

theorem step174769 : Forces 13 101 12 [1,5,0,2,0,8,10,0,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step174770 : Forces 13 101 12 [1,5,11,2,0,8,10,0,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step174771 : Forces 13 101 12 [1,5,0,2,11,8,10,0,0,9,4,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step262851 : Forces 13 101 13 [1,5,0,2,0,8,10,11,0,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262852 : Forces 13 101 13 [1,5,12,2,0,8,10,11,0,9,4,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step433039 : Forces 13 101 16 [1,5,0,2,12,8,10,11,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433040 : Forces 13 101 16 [1,5,15,2,12,8,10,11,0,9,4,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step449331 : Forces 13 101 18 [1,5,0,2,12,8,10,11,15,9,4,3] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449332 : Forces 13 101 18 [1,5,17,2,12,8,10,11,15,9,4,3] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step444793 : Forces 13 101 17 [1,5,0,2,12,8,10,11,15,9,4,3] [] Required := by
  refine splitGap ?_ step449331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433041 : Forces 13 101 16 [1,5,0,2,12,8,10,11,15,9,4,3] [] Required := by
  refine advance 9 12 ?_ step444793
  decide +kernel

theorem step405982 : Forces 13 101 15 [1,5,0,2,12,8,10,11,0,9,4,3] [] Required := by
  refine splitGap ?_ step433039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353303 : Forces 13 101 14 [1,5,0,2,12,8,10,11,0,9,4,3] [] Required := by
  refine advance 3 5 ?_ step405982
  decide +kernel

theorem step262853 : Forces 13 101 13 [1,5,0,2,12,8,10,11,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step353303
  decide +kernel

theorem step262854 : Forces 13 101 13 [1,5,0,2,0,8,10,11,12,9,4,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step174772 : Forces 13 101 12 [1,5,0,2,0,8,10,11,0,9,4,3] [] Required := by
  refine splitGap ?_ step262851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262852⟩, True.intro⟩, step262853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262855 : Forces 13 101 13 [1,5,0,2,0,8,10,0,11,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step262856 : Forces 13 101 13 [1,5,12,2,0,8,10,0,11,9,4,3] [] Required := by
  refine collision 0 4 8 10 20 ?_
  decide +kernel

theorem step262857 : Forces 13 101 13 [1,5,0,2,12,8,10,0,11,9,4,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step405983 : Forces 13 101 15 [1,5,0,2,0,8,10,12,11,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step405984 : Forces 13 101 15 [1,5,14,2,0,8,10,12,11,9,4,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step405985 : Forces 13 101 15 [1,5,0,2,14,8,10,12,11,9,4,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step353304 : Forces 13 101 14 [1,5,0,2,0,8,10,12,11,9,4,3] [] Required := by
  refine splitGap ?_ step405983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405984⟩, True.intro⟩, step405985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262858 : Forces 13 101 13 [1,5,0,2,0,8,10,12,11,9,4,3] [] Required := by
  refine advance 9 11 ?_ step353304
  decide +kernel

theorem step174773 : Forces 13 101 12 [1,5,0,2,0,8,10,0,11,9,4,3] [] Required := by
  refine splitGap ?_ step262855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262856⟩, True.intro⟩, step262857⟩, True.intro⟩, True.intro⟩, step262858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108316 : Forces 13 101 11 [1,5,0,2,0,8,10,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step174769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174770⟩, True.intro⟩, step174771⟩, True.intro⟩, True.intro⟩, step174772⟩, step174773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174774 : Forces 13 101 12 [1,5,0,2,0,8,0,10,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174775 : Forces 13 101 12 [1,5,11,2,0,8,0,10,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step174776 : Forces 13 101 12 [1,5,0,2,11,8,0,10,0,9,4,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step262859 : Forces 13 101 13 [1,5,0,2,0,8,11,10,0,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262860 : Forces 13 101 13 [1,5,12,2,0,8,11,10,0,9,4,3] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step433042 : Forces 13 101 16 [1,5,0,2,12,8,11,10,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433043 : Forces 13 101 16 [1,5,15,2,12,8,11,10,0,9,4,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step433044 : Forces 13 101 16 [1,5,0,2,12,8,11,10,15,9,4,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step405986 : Forces 13 101 15 [1,5,0,2,12,8,11,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step433042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353305 : Forces 13 101 14 [1,5,0,2,12,8,11,10,0,9,4,3] [] Required := by
  refine advance 3 5 ?_ step405986
  decide +kernel

theorem step262861 : Forces 13 101 13 [1,5,0,2,12,8,11,10,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step353305
  decide +kernel

theorem step262862 : Forces 13 101 13 [1,5,0,2,0,8,11,10,12,9,4,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step174777 : Forces 13 101 12 [1,5,0,2,0,8,11,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step262859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262860⟩, True.intro⟩, step262861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262863 : Forces 13 101 13 [1,5,0,2,0,8,0,10,11,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262864 : Forces 13 101 13 [1,5,12,2,0,8,0,10,11,9,4,3] [] Required := by
  refine collision 0 4 8 10 20 ?_
  decide +kernel

theorem step262865 : Forces 13 101 13 [1,5,0,2,12,8,0,10,11,9,4,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step262866 : Forces 13 101 13 [1,5,0,2,0,8,12,10,11,9,4,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step174778 : Forces 13 101 12 [1,5,0,2,0,8,0,10,11,9,4,3] [] Required := by
  refine splitGap ?_ step262863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262864⟩, True.intro⟩, step262865⟩, True.intro⟩, step262866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108317 : Forces 13 101 11 [1,5,0,2,0,8,0,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step174774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174775⟩, True.intro⟩, step174776⟩, True.intro⟩, step174777⟩, True.intro⟩, step174778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174779 : Forces 13 101 12 [1,5,0,2,0,8,0,0,10,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step174780 : Forces 13 101 12 [1,5,11,2,0,8,0,0,10,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step174781 : Forces 13 101 12 [1,5,0,2,11,8,0,0,10,9,4,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step174782 : Forces 13 101 12 [1,5,0,2,0,8,11,0,10,9,4,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step262867 : Forces 13 101 13 [1,5,0,2,0,8,0,11,10,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step262868 : Forces 13 101 13 [1,5,12,2,0,8,0,11,10,9,4,3] [] Required := by
  refine collision 1 4 8 10 19 ?_
  decide +kernel

theorem step262869 : Forces 13 101 13 [1,5,0,2,12,8,0,11,10,9,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] ?_
  decide +kernel

theorem step262870 : Forces 13 101 13 [1,5,0,2,0,8,12,11,10,9,4,3] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step174783 : Forces 13 101 12 [1,5,0,2,0,8,0,11,10,9,4,3] [] Required := by
  refine splitGap ?_ step262867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262868⟩, True.intro⟩, step262869⟩, True.intro⟩, step262870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108318 : Forces 13 101 11 [1,5,0,2,0,8,0,0,10,9,4,3] [] Required := by
  refine splitGap ?_ step174779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174780⟩, True.intro⟩, step174781⟩, True.intro⟩, step174782⟩, step174783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56359 : Forces 13 101 10 [1,5,0,2,0,8,0,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step108313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108314⟩, True.intro⟩, step108315⟩, True.intro⟩, step108316⟩, step108317⟩, step108318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25484 : Forces 13 101 9 [1,5,0,2,0,8,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step56353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56354⟩, True.intro⟩, step56355⟩, True.intro⟩, step56356⟩, step56357⟩, step56358⟩, step56359⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
