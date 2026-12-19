import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22907 : Forces 13 101 9 [1,2,0,0,0,0,6,7,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step22908 : Forces 13 101 9 [1,2,8,0,0,0,6,7,0,0,4,5] [] Required := by
  refine priced 10001 [(571,p 0x195494a079a58841842082102),(572,p 0x194c94a079a58841842082102),(286,p 0x194c94a079658841842082102),(1142,p 0x194c94a07962908),(572,p 0x194c94a06962108),(3143,p 0x25291a294a)] ?_
  decide +kernel

theorem step101912 : Forces 13 101 11 [1,2,0,8,0,0,6,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step101913 : Forces 13 101 11 [1,2,10,8,0,0,6,7,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step167672 : Forces 13 101 12 [1,2,0,8,10,0,6,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step167673 : Forces 13 101 12 [1,2,11,8,10,0,6,7,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step254928 : Forces 13 101 13 [1,2,0,8,10,11,6,7,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254929 : Forces 13 101 13 [1,2,12,8,10,11,6,7,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step404315 : Forces 13 101 15 [1,2,0,8,10,11,6,7,12,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404316 : Forces 13 101 15 [1,2,14,8,10,11,6,7,12,0,4,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step404317 : Forces 13 101 15 [1,2,0,8,10,11,6,7,12,14,4,5] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step349871 : Forces 13 101 14 [1,2,0,8,10,11,6,7,12,0,4,5] [] Required := by
  refine splitGap ?_ step404315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254930 : Forces 13 101 13 [1,2,0,8,10,11,6,7,12,0,4,5] [] Required := by
  refine advance 6 8 ?_ step349871
  decide +kernel

theorem step254931 : Forces 13 101 13 [1,2,0,8,10,11,6,7,0,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step167674 : Forces 13 101 12 [1,2,0,8,10,11,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step254928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254930⟩, step254931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167675 : Forces 13 101 12 [1,2,0,8,10,0,6,7,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step254932 : Forces 13 101 13 [1,2,0,8,10,0,6,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step254933 : Forces 13 101 13 [1,2,12,8,10,0,6,7,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step254934 : Forces 13 101 13 [1,2,0,8,10,12,6,7,0,11,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step254935 : Forces 13 101 13 [1,2,0,8,10,0,6,7,12,11,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step167676 : Forces 13 101 12 [1,2,0,8,10,0,6,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step254932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254933⟩, True.intro⟩, True.intro⟩, step254934⟩, True.intro⟩, True.intro⟩, step254935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101914 : Forces 13 101 11 [1,2,0,8,10,0,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step167672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167673⟩, True.intro⟩, True.intro⟩, step167674⟩, True.intro⟩, True.intro⟩, step167675⟩, step167676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167677 : Forces 13 101 12 [1,2,0,8,0,10,6,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step167678 : Forces 13 101 12 [1,2,11,8,0,10,6,7,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step254936 : Forces 13 101 13 [1,2,0,8,11,10,6,7,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254937 : Forces 13 101 13 [1,2,12,8,11,10,6,7,0,0,4,5] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step254938 : Forces 13 101 13 [1,2,0,8,11,10,6,7,12,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step254939 : Forces 13 101 13 [1,2,0,8,11,10,6,7,0,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step167679 : Forces 13 101 12 [1,2,0,8,11,10,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step254936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254938⟩, step254939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254940 : Forces 13 101 13 [1,2,0,8,0,10,6,7,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254941 : Forces 13 101 13 [1,2,12,8,0,10,6,7,11,0,4,5] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step404318 : Forces 13 101 15 [1,2,0,8,12,10,6,7,11,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404319 : Forces 13 101 15 [1,2,14,8,12,10,6,7,11,0,4,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step404320 : Forces 13 101 15 [1,2,0,8,12,10,6,7,11,14,4,5] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step349872 : Forces 13 101 14 [1,2,0,8,12,10,6,7,11,0,4,5] [] Required := by
  refine splitGap ?_ step404318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254942 : Forces 13 101 13 [1,2,0,8,12,10,6,7,11,0,4,5] [] Required := by
  refine advance 6 8 ?_ step349872
  decide +kernel

theorem step254943 : Forces 13 101 13 [1,2,0,8,0,10,6,7,11,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167680 : Forces 13 101 12 [1,2,0,8,0,10,6,7,11,0,4,5] [] Required := by
  refine splitGap ?_ step254940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254941⟩, True.intro⟩, step254942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254944 : Forces 13 101 13 [1,2,0,8,0,10,6,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step254945 : Forces 13 101 13 [1,2,12,8,0,10,6,7,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step254946 : Forces 13 101 13 [1,2,0,8,12,10,6,7,0,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step254947 : Forces 13 101 13 [1,2,0,8,0,10,6,7,12,11,4,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step167681 : Forces 13 101 12 [1,2,0,8,0,10,6,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step254944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254945⟩, True.intro⟩, step254946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101915 : Forces 13 101 11 [1,2,0,8,0,10,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step167677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167678⟩, True.intro⟩, step167679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167680⟩, step167681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167682 : Forces 13 101 12 [1,2,0,8,0,0,6,7,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step167683 : Forces 13 101 12 [1,2,11,8,0,0,6,7,10,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step254948 : Forces 13 101 13 [1,2,0,8,11,0,6,7,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step254949 : Forces 13 101 13 [1,2,12,8,11,0,6,7,10,0,4,5] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step254950 : Forces 13 101 13 [1,2,0,8,11,12,6,7,10,0,4,5] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step254951 : Forces 13 101 13 [1,2,0,8,11,0,6,7,10,12,4,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step167684 : Forces 13 101 12 [1,2,0,8,11,0,6,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step254948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254949⟩, True.intro⟩, True.intro⟩, step254950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167685 : Forces 13 101 12 [1,2,0,8,0,11,6,7,10,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step167686 : Forces 13 101 12 [1,2,0,8,0,0,6,7,10,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step101916 : Forces 13 101 11 [1,2,0,8,0,0,6,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step167682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167683⟩, True.intro⟩, step167684⟩, step167685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167687 : Forces 13 101 12 [1,2,0,8,0,0,6,7,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step167688 : Forces 13 101 12 [1,2,11,8,0,0,6,7,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step167689 : Forces 13 101 12 [1,2,0,8,11,0,6,7,0,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step254952 : Forces 13 101 13 [1,2,0,8,0,11,6,7,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step254953 : Forces 13 101 13 [1,2,12,8,0,11,6,7,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step432361 : Forces 13 101 16 [1,2,0,8,12,11,6,7,0,10,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432362 : Forces 13 101 16 [1,2,15,8,12,11,6,7,0,10,4,5] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step432363 : Forces 13 101 16 [1,2,0,8,12,11,6,7,15,10,4,5] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step404321 : Forces 13 101 15 [1,2,0,8,12,11,6,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step432361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349873 : Forces 13 101 14 [1,2,0,8,12,11,6,7,0,10,4,5] [] Required := by
  refine advance 9 11 ?_ step404321
  decide +kernel

theorem step254954 : Forces 13 101 13 [1,2,0,8,12,11,6,7,0,10,4,5] [] Required := by
  refine advance 6 8 ?_ step349873
  decide +kernel

theorem step254955 : Forces 13 101 13 [1,2,0,8,0,11,6,7,12,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step167690 : Forces 13 101 12 [1,2,0,8,0,11,6,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step254952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254953⟩, True.intro⟩, step254954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167691 : Forces 13 101 12 [1,2,0,8,0,0,6,7,11,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step101917 : Forces 13 101 11 [1,2,0,8,0,0,6,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step167687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167688⟩, True.intro⟩, step167689⟩, step167690⟩, True.intro⟩, True.intro⟩, step167691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51317 : Forces 13 101 10 [1,2,0,8,0,0,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step101912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101913⟩, True.intro⟩, step101914⟩, step101915⟩, True.intro⟩, True.intro⟩, step101916⟩, step101917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22909 : Forces 13 101 9 [1,2,0,8,0,0,6,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51317
  decide +kernel

theorem step101918 : Forces 13 101 11 [1,2,0,0,8,0,6,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step101919 : Forces 13 101 11 [1,2,10,0,8,0,6,7,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step167692 : Forces 13 101 12 [1,2,0,10,8,0,6,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step167693 : Forces 13 101 12 [1,2,11,10,8,0,6,7,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step254956 : Forces 13 101 13 [1,2,0,10,8,11,6,7,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254957 : Forces 13 101 13 [1,2,12,10,8,11,6,7,0,0,4,5] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step254958 : Forces 13 101 13 [1,2,0,10,8,11,6,7,12,0,4,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step404322 : Forces 13 101 15 [1,2,0,10,8,11,6,7,0,12,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404323 : Forces 13 101 15 [1,2,14,10,8,11,6,7,0,12,4,5] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step404324 : Forces 13 101 15 [1,2,0,10,8,11,6,7,14,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step349874 : Forces 13 101 14 [1,2,0,10,8,11,6,7,0,12,4,5] [] Required := by
  refine splitGap ?_ step404322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254959 : Forces 13 101 13 [1,2,0,10,8,11,6,7,0,12,4,5] [] Required := by
  refine advance 6 8 ?_ step349874
  decide +kernel

theorem step167694 : Forces 13 101 12 [1,2,0,10,8,11,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step254956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254958⟩, step254959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167695 : Forces 13 101 12 [1,2,0,10,8,0,6,7,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step254960 : Forces 13 101 13 [1,2,0,10,8,0,6,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step254961 : Forces 13 101 13 [1,2,12,10,8,0,6,7,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254962 : Forces 13 101 13 [1,2,0,10,8,12,6,7,0,11,4,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step254963 : Forces 13 101 13 [1,2,0,10,8,0,6,7,12,11,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step167696 : Forces 13 101 12 [1,2,0,10,8,0,6,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step254960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254961⟩, True.intro⟩, True.intro⟩, step254962⟩, True.intro⟩, True.intro⟩, step254963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101920 : Forces 13 101 11 [1,2,0,10,8,0,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step167692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167693⟩, True.intro⟩, True.intro⟩, step167694⟩, True.intro⟩, True.intro⟩, step167695⟩, step167696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167697 : Forces 13 101 12 [1,2,0,0,8,10,6,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step167698 : Forces 13 101 12 [1,2,11,0,8,10,6,7,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step254964 : Forces 13 101 13 [1,2,0,11,8,10,6,7,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254965 : Forces 13 101 13 [1,2,12,11,8,10,6,7,0,0,4,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step254966 : Forces 13 101 13 [1,2,0,11,8,10,6,7,12,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step254967 : Forces 13 101 13 [1,2,0,11,8,10,6,7,0,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167699 : Forces 13 101 12 [1,2,0,11,8,10,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step254964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254966⟩, step254967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167700 : Forces 13 101 12 [1,2,0,0,8,10,6,7,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step254968 : Forces 13 101 13 [1,2,0,0,8,10,6,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step254969 : Forces 13 101 13 [1,2,12,0,8,10,6,7,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254970 : Forces 13 101 13 [1,2,0,12,8,10,6,7,0,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step254971 : Forces 13 101 13 [1,2,0,0,8,10,6,7,12,11,4,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step167701 : Forces 13 101 12 [1,2,0,0,8,10,6,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step254968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254969⟩, step254970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101921 : Forces 13 101 11 [1,2,0,0,8,10,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step167697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167698⟩, step167699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167700⟩, step167701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167702 : Forces 13 101 12 [1,2,0,0,8,0,6,7,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step167703 : Forces 13 101 12 [1,2,11,0,8,0,6,7,10,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step254972 : Forces 13 101 13 [1,2,0,11,8,0,6,7,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step254973 : Forces 13 101 13 [1,2,12,11,8,0,6,7,10,0,4,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step254974 : Forces 13 101 13 [1,2,0,11,8,12,6,7,10,0,4,5] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step254975 : Forces 13 101 13 [1,2,0,11,8,0,6,7,10,12,4,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step167704 : Forces 13 101 12 [1,2,0,11,8,0,6,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step254972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254973⟩, True.intro⟩, True.intro⟩, step254974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167705 : Forces 13 101 12 [1,2,0,0,8,11,6,7,10,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step167706 : Forces 13 101 12 [1,2,0,0,8,0,6,7,10,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step101922 : Forces 13 101 11 [1,2,0,0,8,0,6,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step167702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167703⟩, step167704⟩, True.intro⟩, step167705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167707 : Forces 13 101 12 [1,2,0,0,8,0,6,7,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step167708 : Forces 13 101 12 [1,2,11,0,8,0,6,7,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step167709 : Forces 13 101 12 [1,2,0,11,8,0,6,7,0,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step167710 : Forces 13 101 12 [1,2,0,0,8,11,6,7,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step167711 : Forces 13 101 12 [1,2,0,0,8,0,6,7,11,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step101923 : Forces 13 101 11 [1,2,0,0,8,0,6,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step167707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167708⟩, step167709⟩, True.intro⟩, step167710⟩, True.intro⟩, True.intro⟩, step167711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51318 : Forces 13 101 10 [1,2,0,0,8,0,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step101918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101919⟩, step101920⟩, True.intro⟩, step101921⟩, True.intro⟩, True.intro⟩, step101922⟩, step101923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22910 : Forces 13 101 9 [1,2,0,0,8,0,6,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51318
  decide +kernel

theorem step101924 : Forces 13 101 11 [1,2,0,0,0,8,6,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step101925 : Forces 13 101 11 [1,2,10,0,0,8,6,7,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step167712 : Forces 13 101 12 [1,2,0,10,0,8,6,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step167713 : Forces 13 101 12 [1,2,11,10,0,8,6,7,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step167714 : Forces 13 101 12 [1,2,0,10,11,8,6,7,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step254976 : Forces 13 101 13 [1,2,0,10,0,8,6,7,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254977 : Forces 13 101 13 [1,2,12,10,0,8,6,7,11,0,4,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step432364 : Forces 13 101 16 [1,2,0,10,12,8,6,7,11,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step432365 : Forces 13 101 16 [1,2,15,10,12,8,6,7,11,0,4,5] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step432366 : Forces 13 101 16 [1,2,0,10,12,8,6,7,11,15,4,5] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step404325 : Forces 13 101 15 [1,2,0,10,12,8,6,7,11,0,4,5] [] Required := by
  refine splitGap ?_ step432364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349875 : Forces 13 101 14 [1,2,0,10,12,8,6,7,11,0,4,5] [] Required := by
  refine advance 5 7 ?_ step404325
  decide +kernel

theorem step254978 : Forces 13 101 13 [1,2,0,10,12,8,6,7,11,0,4,5] [] Required := by
  refine advance 6 8 ?_ step349875
  decide +kernel

theorem step254979 : Forces 13 101 13 [1,2,0,10,0,8,6,7,11,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step167715 : Forces 13 101 12 [1,2,0,10,0,8,6,7,11,0,4,5] [] Required := by
  refine splitGap ?_ step254976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254977⟩, True.intro⟩, step254978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254980 : Forces 13 101 13 [1,2,0,10,0,8,6,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step254981 : Forces 13 101 13 [1,2,12,10,0,8,6,7,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254982 : Forces 13 101 13 [1,2,0,10,12,8,6,7,0,11,4,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step254983 : Forces 13 101 13 [1,2,0,10,0,8,6,7,12,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step167716 : Forces 13 101 12 [1,2,0,10,0,8,6,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step254980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254981⟩, True.intro⟩, step254982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101926 : Forces 13 101 11 [1,2,0,10,0,8,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step167712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167713⟩, True.intro⟩, step167714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167715⟩, step167716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167717 : Forces 13 101 12 [1,2,0,0,10,8,6,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step167718 : Forces 13 101 12 [1,2,11,0,10,8,6,7,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step167719 : Forces 13 101 12 [1,2,0,11,10,8,6,7,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step167720 : Forces 13 101 12 [1,2,0,0,10,8,6,7,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step167721 : Forces 13 101 12 [1,2,0,0,10,8,6,7,0,11,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step101927 : Forces 13 101 11 [1,2,0,0,10,8,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step167717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167718⟩, step167719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167720⟩, step167721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167722 : Forces 13 101 12 [1,2,0,0,0,8,6,7,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step167723 : Forces 13 101 12 [1,2,11,0,0,8,6,7,10,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step254984 : Forces 13 101 13 [1,2,0,11,0,8,6,7,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254985 : Forces 13 101 13 [1,2,12,11,0,8,6,7,10,0,4,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step254986 : Forces 13 101 13 [1,2,0,11,12,8,6,7,10,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step254987 : Forces 13 101 13 [1,2,0,11,0,8,6,7,10,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step167724 : Forces 13 101 12 [1,2,0,11,0,8,6,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step254984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254985⟩, True.intro⟩, step254986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254988 : Forces 13 101 13 [1,2,0,0,11,8,6,7,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254989 : Forces 13 101 13 [1,2,12,0,11,8,6,7,10,0,4,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step254990 : Forces 13 101 13 [1,2,0,12,11,8,6,7,10,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step254991 : Forces 13 101 13 [1,2,0,0,11,8,6,7,10,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step167725 : Forces 13 101 12 [1,2,0,0,11,8,6,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step254988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254989⟩, step254990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167726 : Forces 13 101 12 [1,2,0,0,0,8,6,7,10,11,4,5] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step101928 : Forces 13 101 11 [1,2,0,0,0,8,6,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step167722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167723⟩, step167724⟩, step167725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101929 : Forces 13 101 11 [1,2,0,0,0,8,6,7,0,10,4,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step51319 : Forces 13 101 10 [1,2,0,0,0,8,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step101924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101925⟩, step101926⟩, step101927⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101928⟩, step101929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22911 : Forces 13 101 9 [1,2,0,0,0,8,6,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51319
  decide +kernel

theorem step101930 : Forces 13 101 11 [1,2,0,0,0,0,6,7,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step101931 : Forces 13 101 11 [1,2,10,0,0,0,6,7,8,0,4,5] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step167727 : Forces 13 101 12 [1,2,0,10,0,0,6,7,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step167728 : Forces 13 101 12 [1,2,11,10,0,0,6,7,8,0,4,5] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step167729 : Forces 13 101 12 [1,2,0,10,11,0,6,7,8,0,4,5] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step254992 : Forces 13 101 13 [1,2,0,10,0,11,6,7,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254993 : Forces 13 101 13 [1,2,12,10,0,11,6,7,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step404326 : Forces 13 101 15 [1,2,0,10,12,11,6,7,8,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404327 : Forces 13 101 15 [1,2,14,10,12,11,6,7,8,0,4,5] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step404328 : Forces 13 101 15 [1,2,0,10,12,11,6,7,8,14,4,5] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step349876 : Forces 13 101 14 [1,2,0,10,12,11,6,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step404326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254994 : Forces 13 101 13 [1,2,0,10,12,11,6,7,8,0,4,5] [] Required := by
  refine advance 6 8 ?_ step349876
  decide +kernel

theorem step254995 : Forces 13 101 13 [1,2,0,10,0,11,6,7,8,12,4,5] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step167730 : Forces 13 101 12 [1,2,0,10,0,11,6,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step254992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254993⟩, True.intro⟩, step254994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167731 : Forces 13 101 12 [1,2,0,10,0,0,6,7,8,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101932 : Forces 13 101 11 [1,2,0,10,0,0,6,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step167727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167728⟩, True.intro⟩, step167729⟩, step167730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167732 : Forces 13 101 12 [1,2,0,0,10,0,6,7,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step167733 : Forces 13 101 12 [1,2,11,0,10,0,6,7,8,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step167734 : Forces 13 101 12 [1,2,0,11,10,0,6,7,8,0,4,5] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step167735 : Forces 13 101 12 [1,2,0,0,10,11,6,7,8,0,4,5] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step167736 : Forces 13 101 12 [1,2,0,0,10,0,6,7,8,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101933 : Forces 13 101 11 [1,2,0,0,10,0,6,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step167732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167733⟩, step167734⟩, True.intro⟩, step167735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167737 : Forces 13 101 12 [1,2,0,0,0,10,6,7,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step167738 : Forces 13 101 12 [1,2,11,0,0,10,6,7,8,0,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step254996 : Forces 13 101 13 [1,2,0,11,0,10,6,7,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254997 : Forces 13 101 13 [1,2,12,11,0,10,6,7,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step254998 : Forces 13 101 13 [1,2,0,11,12,10,6,7,8,0,4,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step254999 : Forces 13 101 13 [1,2,0,11,0,10,6,7,8,12,4,5] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step167739 : Forces 13 101 12 [1,2,0,11,0,10,6,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step254996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254997⟩, True.intro⟩, step254998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167740 : Forces 13 101 12 [1,2,0,0,11,10,6,7,8,0,4,5] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step167741 : Forces 13 101 12 [1,2,0,0,0,10,6,7,8,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101934 : Forces 13 101 11 [1,2,0,0,0,10,6,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step167737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167738⟩, step167739⟩, step167740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101935 : Forces 13 101 11 [1,2,0,0,0,0,6,7,8,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step51320 : Forces 13 101 10 [1,2,0,0,0,0,6,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step101930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101931⟩, step101932⟩, step101933⟩, step101934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22912 : Forces 13 101 9 [1,2,0,0,0,0,6,7,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51320
  decide +kernel

theorem step101936 : Forces 13 101 11 [1,2,0,0,0,0,6,7,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step101937 : Forces 13 101 11 [1,2,10,0,0,0,6,7,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step167742 : Forces 13 101 12 [1,2,0,10,0,0,6,7,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step167743 : Forces 13 101 12 [1,2,11,10,0,0,6,7,0,8,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step404329 : Forces 13 101 15 [1,2,0,10,11,0,6,7,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step404330 : Forces 13 101 15 [1,2,14,10,11,0,6,7,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step432367 : Forces 13 101 16 [1,2,0,10,11,14,6,7,0,8,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432368 : Forces 13 101 16 [1,2,15,10,11,14,6,7,0,8,4,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432369 : Forces 13 101 16 [1,2,0,10,11,14,6,7,15,8,4,5] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step404331 : Forces 13 101 15 [1,2,0,10,11,14,6,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step432367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404332 : Forces 13 101 15 [1,2,0,10,11,0,6,7,14,8,4,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step349877 : Forces 13 101 14 [1,2,0,10,11,0,6,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step404329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404330⟩, True.intro⟩, True.intro⟩, step404331⟩, True.intro⟩, True.intro⟩, step404332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255000 : Forces 13 101 13 [1,2,0,10,11,0,6,7,0,8,4,5] [] Required := by
  refine advance 6 8 ?_ step349877
  decide +kernel

theorem step167744 : Forces 13 101 12 [1,2,0,10,11,0,6,7,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step255000
  decide +kernel

theorem step167745 : Forces 13 101 12 [1,2,0,10,0,11,6,7,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step167746 : Forces 13 101 12 [1,2,0,10,0,0,6,7,11,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step101938 : Forces 13 101 11 [1,2,0,10,0,0,6,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step167742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167743⟩, True.intro⟩, step167744⟩, step167745⟩, True.intro⟩, True.intro⟩, step167746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167747 : Forces 13 101 12 [1,2,0,0,10,0,6,7,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step167748 : Forces 13 101 12 [1,2,11,0,10,0,6,7,0,8,4,5] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step404333 : Forces 13 101 15 [1,2,0,11,10,0,6,7,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step404334 : Forces 13 101 15 [1,2,14,11,10,0,6,7,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step432370 : Forces 13 101 16 [1,2,0,11,10,14,6,7,0,8,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432371 : Forces 13 101 16 [1,2,15,11,10,14,6,7,0,8,4,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432372 : Forces 13 101 16 [1,2,0,11,10,14,6,7,15,8,4,5] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step404335 : Forces 13 101 15 [1,2,0,11,10,14,6,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step432370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404336 : Forces 13 101 15 [1,2,0,11,10,0,6,7,14,8,4,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step349878 : Forces 13 101 14 [1,2,0,11,10,0,6,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step404333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404334⟩, True.intro⟩, True.intro⟩, step404335⟩, True.intro⟩, True.intro⟩, step404336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255001 : Forces 13 101 13 [1,2,0,11,10,0,6,7,0,8,4,5] [] Required := by
  refine advance 6 8 ?_ step349878
  decide +kernel

theorem step167749 : Forces 13 101 12 [1,2,0,11,10,0,6,7,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step255001
  decide +kernel

theorem step167750 : Forces 13 101 12 [1,2,0,0,10,11,6,7,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step167751 : Forces 13 101 12 [1,2,0,0,10,0,6,7,11,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step101939 : Forces 13 101 11 [1,2,0,0,10,0,6,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step167747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167748⟩, step167749⟩, True.intro⟩, step167750⟩, True.intro⟩, True.intro⟩, step167751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101940 : Forces 13 101 11 [1,2,0,0,0,10,6,7,0,8,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x4a522c91c318818c2),(6667,p 0x2529162108)] ?_
  decide +kernel

theorem step101941 : Forces 13 101 11 [1,2,0,0,0,0,6,7,10,8,4,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step51321 : Forces 13 101 10 [1,2,0,0,0,0,6,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step101936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101937⟩, step101938⟩, step101939⟩, step101940⟩, True.intro⟩, True.intro⟩, step101941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22913 : Forces 13 101 9 [1,2,0,0,0,0,6,7,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step51321
  decide +kernel

theorem step10650 : Forces 13 101 8 [1,2,0,0,0,0,6,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step22907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22908⟩, step22909⟩, step22910⟩, step22911⟩, True.intro⟩, True.intro⟩, step22912⟩, step22913⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
