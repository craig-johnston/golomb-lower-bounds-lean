import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step120902 : Forces 13 101 11 [1,6,0,8,0,0,4,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step192635 : Forces 13 101 12 [1,6,10,8,0,0,4,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step280971 : Forces 13 101 13 [1,6,10,8,11,0,4,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step280972 : Forces 13 101 13 [1,6,10,8,11,12,4,9,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step280973 : Forces 13 101 13 [1,6,10,8,11,0,4,9,12,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step280974 : Forces 13 101 13 [1,6,10,8,11,0,4,9,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192636 : Forces 13 101 12 [1,6,10,8,11,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step280971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280972⟩, True.intro⟩, True.intro⟩, step280973⟩, step280974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192637 : Forces 13 101 12 [1,6,10,8,0,11,4,9,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step192638 : Forces 13 101 12 [1,6,10,8,0,0,4,9,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step192639 : Forces 13 101 12 [1,6,10,8,0,0,4,9,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120903 : Forces 13 101 11 [1,6,10,8,0,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step192635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192636⟩, step192637⟩, True.intro⟩, True.intro⟩, step192638⟩, step192639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192640 : Forces 13 101 12 [1,6,0,8,10,0,4,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step192641 : Forces 13 101 12 [1,6,11,8,10,0,4,9,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step280975 : Forces 13 101 13 [1,6,0,8,10,11,4,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step280976 : Forces 13 101 13 [1,6,12,8,10,11,4,9,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step280977 : Forces 13 101 13 [1,6,0,8,10,11,4,9,12,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step280978 : Forces 13 101 13 [1,6,0,8,10,11,4,9,0,12,2,3] [] Required := by
  refine priced 2 [(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step192642 : Forces 13 101 12 [1,6,0,8,10,11,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step280975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280977⟩, step280978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280979 : Forces 13 101 13 [1,6,0,8,10,0,4,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step280980 : Forces 13 101 13 [1,6,12,8,10,0,4,9,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step411754 : Forces 13 101 15 [1,6,0,8,10,12,4,9,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411755 : Forces 13 101 15 [1,6,14,8,10,12,4,9,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step411756 : Forces 13 101 15 [1,6,0,8,10,12,4,9,11,14,2,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step364245 : Forces 13 101 14 [1,6,0,8,10,12,4,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step411754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280981 : Forces 13 101 13 [1,6,0,8,10,12,4,9,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step364245
  decide +kernel

theorem step280982 : Forces 13 101 13 [1,6,0,8,10,0,4,9,11,12,2,3] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step192643 : Forces 13 101 12 [1,6,0,8,10,0,4,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step280979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280980⟩, True.intro⟩, True.intro⟩, step280981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192644 : Forces 13 101 12 [1,6,0,8,10,0,4,9,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step120904 : Forces 13 101 11 [1,6,0,8,10,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step192640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192641⟩, True.intro⟩, True.intro⟩, step192642⟩, True.intro⟩, True.intro⟩, step192643⟩, step192644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192645 : Forces 13 101 12 [1,6,0,8,0,10,4,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step280983 : Forces 13 101 13 [1,6,11,8,0,10,4,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step280984 : Forces 13 101 13 [1,6,11,8,12,10,4,9,0,0,2,3] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step280985 : Forces 13 101 13 [1,6,11,8,0,10,4,9,12,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step280986 : Forces 13 101 13 [1,6,11,8,0,10,4,9,0,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192646 : Forces 13 101 12 [1,6,11,8,0,10,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step280983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280985⟩, step280986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280987 : Forces 13 101 13 [1,6,0,8,11,10,4,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step280988 : Forces 13 101 13 [1,6,12,8,11,10,4,9,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step280989 : Forces 13 101 13 [1,6,0,8,11,10,4,9,12,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step280990 : Forces 13 101 13 [1,6,0,8,11,10,4,9,0,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192647 : Forces 13 101 12 [1,6,0,8,11,10,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step280987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280989⟩, step280990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280991 : Forces 13 101 13 [1,6,0,8,0,10,4,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step280992 : Forces 13 101 13 [1,6,12,8,0,10,4,9,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step280993 : Forces 13 101 13 [1,6,0,8,12,10,4,9,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step280994 : Forces 13 101 13 [1,6,0,8,0,10,4,9,11,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192648 : Forces 13 101 12 [1,6,0,8,0,10,4,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step280991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280992⟩, True.intro⟩, step280993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192649 : Forces 13 101 12 [1,6,0,8,0,10,4,9,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step120905 : Forces 13 101 11 [1,6,0,8,0,10,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step192645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192646⟩, True.intro⟩, step192647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192648⟩, step192649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192650 : Forces 13 101 12 [1,6,0,8,0,0,4,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step192651 : Forces 13 101 12 [1,6,11,8,0,0,4,9,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step192652 : Forces 13 101 12 [1,6,0,8,11,0,4,9,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step280995 : Forces 13 101 13 [1,6,0,8,0,11,4,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step280996 : Forces 13 101 13 [1,6,12,8,0,11,4,9,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step280997 : Forces 13 101 13 [1,6,0,8,12,11,4,9,10,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step280998 : Forces 13 101 13 [1,6,0,8,0,11,4,9,10,12,2,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step192653 : Forces 13 101 12 [1,6,0,8,0,11,4,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step280995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280996⟩, True.intro⟩, step280997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192654 : Forces 13 101 12 [1,6,0,8,0,0,4,9,10,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step120906 : Forces 13 101 11 [1,6,0,8,0,0,4,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step192650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192651⟩, True.intro⟩, step192652⟩, step192653⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120907 : Forces 13 101 11 [1,6,0,8,0,0,4,9,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step65863 : Forces 13 101 10 [1,6,0,8,0,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step120902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120903⟩, True.intro⟩, step120904⟩, step120905⟩, True.intro⟩, True.intro⟩, step120906⟩, step120907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120908 : Forces 13 101 11 [1,6,0,8,0,0,4,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step192655 : Forces 13 101 12 [1,6,10,8,0,0,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step280999 : Forces 13 101 13 [1,6,10,8,11,0,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step281000 : Forces 13 101 13 [1,6,10,8,11,12,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step281001 : Forces 13 101 13 [1,6,10,8,11,0,4,12,9,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step281002 : Forces 13 101 13 [1,6,10,8,11,0,4,0,9,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192656 : Forces 13 101 12 [1,6,10,8,11,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step280999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281000⟩, True.intro⟩, step281001⟩, True.intro⟩, step281002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281003 : Forces 13 101 13 [1,6,10,8,0,11,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364246 : Forces 13 101 14 [1,6,10,8,12,11,4,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step364247 : Forces 13 101 14 [1,6,10,8,12,11,4,13,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step364248 : Forces 13 101 14 [1,6,10,8,12,11,4,0,9,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step281004 : Forces 13 101 13 [1,6,10,8,12,11,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step364246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364247⟩, True.intro⟩, step364248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281005 : Forces 13 101 13 [1,6,10,8,0,11,4,12,9,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step281006 : Forces 13 101 13 [1,6,10,8,0,11,4,0,9,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step192657 : Forces 13 101 12 [1,6,10,8,0,11,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281004⟩, True.intro⟩, True.intro⟩, step281005⟩, True.intro⟩, step281006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192658 : Forces 13 101 12 [1,6,10,8,0,0,4,11,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step192659 : Forces 13 101 12 [1,6,10,8,0,0,4,0,9,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120909 : Forces 13 101 11 [1,6,10,8,0,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step192655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192656⟩, step192657⟩, True.intro⟩, step192658⟩, True.intro⟩, step192659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192660 : Forces 13 101 12 [1,6,0,8,10,0,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step192661 : Forces 13 101 12 [1,6,11,8,10,0,4,0,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step281007 : Forces 13 101 13 [1,6,0,8,10,11,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281008 : Forces 13 101 13 [1,6,12,8,10,11,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step281009 : Forces 13 101 13 [1,6,0,8,10,11,4,12,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step281010 : Forces 13 101 13 [1,6,0,8,10,11,4,0,9,12,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step192662 : Forces 13 101 12 [1,6,0,8,10,11,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281009⟩, True.intro⟩, step281010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281011 : Forces 13 101 13 [1,6,0,8,10,0,4,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281012 : Forces 13 101 13 [1,6,12,8,10,0,4,11,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step364249 : Forces 13 101 14 [1,6,0,8,10,12,4,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step364250 : Forces 13 101 14 [1,6,13,8,10,12,4,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step364251 : Forces 13 101 14 [1,6,0,8,10,12,4,11,9,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step281013 : Forces 13 101 13 [1,6,0,8,10,12,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step364249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281014 : Forces 13 101 13 [1,6,0,8,10,0,4,11,9,12,2,3] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step192663 : Forces 13 101 12 [1,6,0,8,10,0,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step281011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281012⟩, True.intro⟩, True.intro⟩, step281013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281015 : Forces 13 101 13 [1,6,0,8,10,0,4,0,9,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step281016 : Forces 13 101 13 [1,6,12,8,10,0,4,0,9,11,2,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step281017 : Forces 13 101 13 [1,6,0,8,10,12,4,0,9,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step281018 : Forces 13 101 13 [1,6,0,8,10,0,4,12,9,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step192664 : Forces 13 101 12 [1,6,0,8,10,0,4,0,9,11,2,3] [] Required := by
  refine splitGap ?_ step281015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281016⟩, True.intro⟩, True.intro⟩, step281017⟩, True.intro⟩, step281018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120910 : Forces 13 101 11 [1,6,0,8,10,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step192660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192661⟩, True.intro⟩, True.intro⟩, step192662⟩, True.intro⟩, step192663⟩, True.intro⟩, step192664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192665 : Forces 13 101 12 [1,6,0,8,0,10,4,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step281019 : Forces 13 101 13 [1,6,11,8,0,10,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step281020 : Forces 13 101 13 [1,6,11,8,12,10,4,0,9,0,2,3] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step281021 : Forces 13 101 13 [1,6,11,8,0,10,4,12,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step281022 : Forces 13 101 13 [1,6,11,8,0,10,4,0,9,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192666 : Forces 13 101 12 [1,6,11,8,0,10,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281020⟩, True.intro⟩, True.intro⟩, step281021⟩, True.intro⟩, step281022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281023 : Forces 13 101 13 [1,6,0,8,11,10,4,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281024 : Forces 13 101 13 [1,6,12,8,11,10,4,0,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step281025 : Forces 13 101 13 [1,6,0,8,11,10,4,12,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step281026 : Forces 13 101 13 [1,6,0,8,11,10,4,0,9,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192667 : Forces 13 101 12 [1,6,0,8,11,10,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step281023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281025⟩, True.intro⟩, step281026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281027 : Forces 13 101 13 [1,6,0,8,0,10,4,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step281028 : Forces 13 101 13 [1,6,12,8,0,10,4,11,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step281029 : Forces 13 101 13 [1,6,0,8,12,10,4,11,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step281030 : Forces 13 101 13 [1,6,0,8,0,10,4,11,9,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192668 : Forces 13 101 12 [1,6,0,8,0,10,4,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step281027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281028⟩, True.intro⟩, step281029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281031 : Forces 13 101 13 [1,6,0,8,0,10,4,0,9,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step281032 : Forces 13 101 13 [1,6,12,8,0,10,4,0,9,11,2,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step281033 : Forces 13 101 13 [1,6,0,8,12,10,4,0,9,11,2,3] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step281034 : Forces 13 101 13 [1,6,0,8,0,10,4,12,9,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step192669 : Forces 13 101 12 [1,6,0,8,0,10,4,0,9,11,2,3] [] Required := by
  refine splitGap ?_ step281031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281032⟩, True.intro⟩, step281033⟩, True.intro⟩, True.intro⟩, step281034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120911 : Forces 13 101 11 [1,6,0,8,0,10,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step192665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192666⟩, True.intro⟩, step192667⟩, True.intro⟩, True.intro⟩, step192668⟩, True.intro⟩, step192669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192670 : Forces 13 101 12 [1,6,0,8,0,0,4,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step192671 : Forces 13 101 12 [1,6,11,8,0,0,4,10,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step192672 : Forces 13 101 12 [1,6,0,8,11,0,4,10,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step281035 : Forces 13 101 13 [1,6,0,8,0,11,4,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step281036 : Forces 13 101 13 [1,6,12,8,0,11,4,10,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step281037 : Forces 13 101 13 [1,6,0,8,12,11,4,10,9,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step281038 : Forces 13 101 13 [1,6,0,8,0,11,4,10,9,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step192673 : Forces 13 101 12 [1,6,0,8,0,11,4,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step281035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281036⟩, True.intro⟩, step281037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192674 : Forces 13 101 12 [1,6,0,8,0,0,4,10,9,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step120912 : Forces 13 101 11 [1,6,0,8,0,0,4,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step192670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192671⟩, True.intro⟩, step192672⟩, step192673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192675 : Forces 13 101 12 [1,6,0,8,0,0,4,0,9,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step192676 : Forces 13 101 12 [1,6,11,8,0,0,4,0,9,10,2,3] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step192677 : Forces 13 101 12 [1,6,0,8,11,0,4,0,9,10,2,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step192678 : Forces 13 101 12 [1,6,0,8,0,11,4,0,9,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step192679 : Forces 13 101 12 [1,6,0,8,0,0,4,11,9,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step120913 : Forces 13 101 11 [1,6,0,8,0,0,4,0,9,10,2,3] [] Required := by
  refine splitGap ?_ step192675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192676⟩, True.intro⟩, step192677⟩, step192678⟩, True.intro⟩, step192679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65864 : Forces 13 101 10 [1,6,0,8,0,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step120908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120909⟩, True.intro⟩, step120910⟩, step120911⟩, True.intro⟩, step120912⟩, True.intro⟩, step120913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120914 : Forces 13 101 11 [1,6,0,8,0,0,4,0,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step120915 : Forces 13 101 11 [1,6,10,8,0,0,4,0,0,9,2,3] [] Required := by
  refine priced 10000 [(833,p 0x32992838f3452902946),(834,p 0x1744841c7962948),(2500,p 0x1344841c7962948)] ?_
  decide +kernel

theorem step281039 : Forces 13 101 13 [1,6,0,8,10,0,4,0,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step281040 : Forces 13 101 13 [1,6,12,8,10,0,4,0,0,9,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step364252 : Forces 13 101 14 [1,6,0,8,10,12,4,0,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step364253 : Forces 13 101 14 [1,6,13,8,10,12,4,0,0,9,2,3] [] Required := by
  refine priced 2 [(1,p 0x9a2420e)] ?_
  decide +kernel

theorem step364254 : Forces 13 101 14 [1,6,0,8,10,12,4,13,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step364255 : Forces 13 101 14 [1,6,0,8,10,12,4,0,13,9,2,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step281041 : Forces 13 101 13 [1,6,0,8,10,12,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step364252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364254⟩, step364255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364256 : Forces 13 101 14 [1,6,0,8,10,0,4,12,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step364257 : Forces 13 101 14 [1,6,13,8,10,0,4,12,0,9,2,3] [] Required := by
  refine priced 2 [(1,p 0x94a4398c),(1,p 0x4a52)] ?_
  decide +kernel

theorem step364258 : Forces 13 101 14 [1,6,0,8,10,13,4,12,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step435636 : Forces 13 101 16 [1,6,0,8,10,0,4,12,13,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435637 : Forces 13 101 16 [1,6,15,8,10,0,4,12,13,9,2,3] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step435638 : Forces 13 101 16 [1,6,0,8,10,15,4,12,13,9,2,3] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step411757 : Forces 13 101 15 [1,6,0,8,10,0,4,12,13,9,2,3] [] Required := by
  refine splitGap ?_ step435636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435637⟩, True.intro⟩, True.intro⟩, step435638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364259 : Forces 13 101 14 [1,6,0,8,10,0,4,12,13,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411757
  decide +kernel

theorem step281042 : Forces 13 101 13 [1,6,0,8,10,0,4,12,0,9,2,3] [] Required := by
  refine splitGap ?_ step364256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364257⟩, True.intro⟩, True.intro⟩, step364258⟩, True.intro⟩, True.intro⟩, step364259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364260 : Forces 13 101 14 [1,6,0,8,10,0,4,0,12,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step364261 : Forces 13 101 14 [1,6,13,8,10,0,4,0,12,9,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step364262 : Forces 13 101 14 [1,6,0,8,10,13,4,0,12,9,2,3] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step435639 : Forces 13 101 16 [1,6,0,8,10,0,4,13,12,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435640 : Forces 13 101 16 [1,6,15,8,10,0,4,13,12,9,2,3] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step435641 : Forces 13 101 16 [1,6,0,8,10,15,4,13,12,9,2,3] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step411758 : Forces 13 101 15 [1,6,0,8,10,0,4,13,12,9,2,3] [] Required := by
  refine splitGap ?_ step435639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435640⟩, True.intro⟩, True.intro⟩, step435641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364263 : Forces 13 101 14 [1,6,0,8,10,0,4,13,12,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411758
  decide +kernel

theorem step281043 : Forces 13 101 13 [1,6,0,8,10,0,4,0,12,9,2,3] [] Required := by
  refine splitGap ?_ step364260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364261⟩, True.intro⟩, True.intro⟩, step364262⟩, True.intro⟩, step364263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192680 : Forces 13 101 12 [1,6,0,8,10,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step281039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281040⟩, True.intro⟩, True.intro⟩, step281041⟩, True.intro⟩, step281042⟩, step281043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120916 : Forces 13 101 11 [1,6,0,8,10,0,4,0,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step192680
  decide +kernel

theorem step120917 : Forces 13 101 11 [1,6,0,8,0,10,4,0,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step120918 : Forces 13 101 11 [1,6,0,8,0,0,4,10,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step281044 : Forces 13 101 13 [1,6,0,8,0,0,4,0,10,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step281045 : Forces 13 101 13 [1,6,12,8,0,0,4,0,10,9,2,3] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step364264 : Forces 13 101 14 [1,6,0,8,12,0,4,0,10,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step364265 : Forces 13 101 14 [1,6,13,8,12,0,4,0,10,9,2,3] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step435642 : Forces 13 101 16 [1,6,0,8,12,13,4,0,10,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step435643 : Forces 13 101 16 [1,6,15,8,12,13,4,0,10,9,2,3] [] Required := by
  refine collision 1 3 8 11 21 ?_
  decide +kernel

theorem step435644 : Forces 13 101 16 [1,6,0,8,12,13,4,15,10,9,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step411759 : Forces 13 101 15 [1,6,0,8,12,13,4,0,10,9,2,3] [] Required := by
  refine splitGap ?_ step435642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364266 : Forces 13 101 14 [1,6,0,8,12,13,4,0,10,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411759
  decide +kernel

theorem step364267 : Forces 13 101 14 [1,6,0,8,12,0,4,13,10,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step281046 : Forces 13 101 13 [1,6,0,8,12,0,4,0,10,9,2,3] [] Required := by
  refine splitGap ?_ step364264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364265⟩, True.intro⟩, True.intro⟩, step364266⟩, True.intro⟩, step364267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364268 : Forces 13 101 14 [1,6,0,8,0,12,4,0,10,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step364269 : Forces 13 101 14 [1,6,13,8,0,12,4,0,10,9,2,3] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step364270 : Forces 13 101 14 [1,6,0,8,13,12,4,0,10,9,2,3] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step364271 : Forces 13 101 14 [1,6,0,8,0,12,4,13,10,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x529418c6)] ?_
  decide +kernel

theorem step281047 : Forces 13 101 13 [1,6,0,8,0,12,4,0,10,9,2,3] [] Required := by
  refine splitGap ?_ step364268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364269⟩, True.intro⟩, step364270⟩, True.intro⟩, True.intro⟩, step364271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281048 : Forces 13 101 13 [1,6,0,8,0,0,4,12,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step192681 : Forces 13 101 12 [1,6,0,8,0,0,4,0,10,9,2,3] [] Required := by
  refine splitGap ?_ step281044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281045⟩, True.intro⟩, step281046⟩, step281047⟩, True.intro⟩, step281048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120919 : Forces 13 101 11 [1,6,0,8,0,0,4,0,10,9,2,3] [] Required := by
  refine advance 9 11 ?_ step192681
  decide +kernel

theorem step65865 : Forces 13 101 10 [1,6,0,8,0,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step120914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120915⟩, True.intro⟩, step120916⟩, step120917⟩, True.intro⟩, step120918⟩, step120919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65866 : Forces 13 101 10 [1,6,0,0,8,0,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step120920 : Forces 13 101 11 [1,6,9,0,8,0,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step192682 : Forces 13 101 12 [1,6,9,10,8,0,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step192683 : Forces 13 101 12 [1,6,9,10,8,11,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step192684 : Forces 13 101 12 [1,6,9,10,8,0,4,11,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step281049 : Forces 13 101 13 [1,6,9,10,8,0,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step281050 : Forces 13 101 13 [1,6,9,10,8,12,4,0,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step281051 : Forces 13 101 13 [1,6,9,10,8,0,4,12,11,0,2,3] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step281052 : Forces 13 101 13 [1,6,9,10,8,0,4,0,11,12,2,3] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step192685 : Forces 13 101 12 [1,6,9,10,8,0,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step281049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281050⟩, True.intro⟩, step281051⟩, True.intro⟩, step281052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192686 : Forces 13 101 12 [1,6,9,10,8,0,4,0,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120921 : Forces 13 101 11 [1,6,9,10,8,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192683⟩, True.intro⟩, step192684⟩, step192685⟩, step192686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192687 : Forces 13 101 12 [1,6,9,0,8,10,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step192688 : Forces 13 101 12 [1,6,9,11,8,10,4,0,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xcb29928389418420a),(1,p 0x6574c841c420c)] ?_
  decide +kernel

theorem step192689 : Forces 13 101 12 [1,6,9,0,8,10,4,11,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step281053 : Forces 13 101 13 [1,6,9,0,8,10,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step281054 : Forces 13 101 13 [1,6,9,12,8,10,4,0,11,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step281055 : Forces 13 101 13 [1,6,9,0,8,10,4,12,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step281056 : Forces 13 101 13 [1,6,9,0,8,10,4,0,11,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192690 : Forces 13 101 12 [1,6,9,0,8,10,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step281053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281055⟩, True.intro⟩, step281056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192691 : Forces 13 101 12 [1,6,9,0,8,10,4,0,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120922 : Forces 13 101 11 [1,6,9,0,8,10,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192689⟩, step192690⟩, step192691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192692 : Forces 13 101 12 [1,6,9,0,8,0,4,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step281057 : Forces 13 101 13 [1,6,9,11,8,0,4,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step281058 : Forces 13 101 13 [1,6,9,11,8,12,4,10,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step281059 : Forces 13 101 13 [1,6,9,11,8,0,4,10,12,0,2,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step281060 : Forces 13 101 13 [1,6,9,11,8,0,4,10,0,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step192693 : Forces 13 101 12 [1,6,9,11,8,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step281057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281058⟩, True.intro⟩, True.intro⟩, step281059⟩, step281060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192694 : Forces 13 101 12 [1,6,9,0,8,11,4,10,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step281061 : Forces 13 101 13 [1,6,9,0,8,0,4,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step281062 : Forces 13 101 13 [1,6,9,12,8,0,4,10,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step281063 : Forces 13 101 13 [1,6,9,0,8,12,4,10,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step281064 : Forces 13 101 13 [1,6,9,0,8,0,4,10,11,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step192695 : Forces 13 101 12 [1,6,9,0,8,0,4,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step281061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281062⟩, True.intro⟩, step281063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192696 : Forces 13 101 12 [1,6,9,0,8,0,4,10,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120923 : Forces 13 101 11 [1,6,9,0,8,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step192692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192693⟩, True.intro⟩, step192694⟩, True.intro⟩, True.intro⟩, step192695⟩, step192696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192697 : Forces 13 101 12 [1,6,9,0,8,0,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step281065 : Forces 13 101 13 [1,6,9,11,8,0,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step281066 : Forces 13 101 13 [1,6,9,11,8,12,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step281067 : Forces 13 101 13 [1,6,9,11,8,0,4,12,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step281068 : Forces 13 101 13 [1,6,9,11,8,0,4,0,10,12,2,3] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step192698 : Forces 13 101 12 [1,6,9,11,8,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step281065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281066⟩, True.intro⟩, step281067⟩, True.intro⟩, step281068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192699 : Forces 13 101 12 [1,6,9,0,8,11,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step192700 : Forces 13 101 12 [1,6,9,0,8,0,4,11,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step192701 : Forces 13 101 12 [1,6,9,0,8,0,4,0,10,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120924 : Forces 13 101 11 [1,6,9,0,8,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step192697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192698⟩, True.intro⟩, step192699⟩, True.intro⟩, step192700⟩, True.intro⟩, step192701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120925 : Forces 13 101 11 [1,6,9,0,8,0,4,0,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step65867 : Forces 13 101 10 [1,6,9,0,8,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120921⟩, True.intro⟩, step120922⟩, True.intro⟩, step120923⟩, step120924⟩, step120925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120926 : Forces 13 101 11 [1,6,0,9,8,0,4,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step120927 : Forces 13 101 11 [1,6,10,9,8,0,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step192702 : Forces 13 101 12 [1,6,0,9,8,10,4,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step192703 : Forces 13 101 12 [1,6,11,9,8,10,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step281069 : Forces 13 101 13 [1,6,0,9,8,10,4,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step281070 : Forces 13 101 13 [1,6,12,9,8,10,4,11,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step281071 : Forces 13 101 13 [1,6,0,9,8,10,4,11,12,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step281072 : Forces 13 101 13 [1,6,0,9,8,10,4,11,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step192704 : Forces 13 101 12 [1,6,0,9,8,10,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step281069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281071⟩, step281072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281073 : Forces 13 101 13 [1,6,0,9,8,10,4,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281074 : Forces 13 101 13 [1,6,12,9,8,10,4,0,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step281075 : Forces 13 101 13 [1,6,0,9,8,10,4,12,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step281076 : Forces 13 101 13 [1,6,0,9,8,10,4,0,11,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step192705 : Forces 13 101 12 [1,6,0,9,8,10,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step281073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281075⟩, True.intro⟩, step281076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281077 : Forces 13 101 13 [1,6,0,9,8,10,4,0,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step281078 : Forces 13 101 13 [1,6,12,9,8,10,4,0,0,11,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step281079 : Forces 13 101 13 [1,6,0,9,8,10,4,12,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step435645 : Forces 13 101 16 [1,6,0,9,8,10,4,0,12,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step435646 : Forces 13 101 16 [1,6,15,9,8,10,4,0,12,11,2,3] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step435647 : Forces 13 101 16 [1,6,0,9,8,10,4,15,12,11,2,3] [] Required := by
  refine collision 3 6 7 9 27 ?_
  decide +kernel

theorem step411760 : Forces 13 101 15 [1,6,0,9,8,10,4,0,12,11,2,3] [] Required := by
  refine splitGap ?_ step435645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364272 : Forces 13 101 14 [1,6,0,9,8,10,4,0,12,11,2,3] [] Required := by
  refine advance 5 7 ?_ step411760
  decide +kernel

theorem step281080 : Forces 13 101 13 [1,6,0,9,8,10,4,0,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step364272
  decide +kernel

theorem step192706 : Forces 13 101 12 [1,6,0,9,8,10,4,0,0,11,2,3] [] Required := by
  refine splitGap ?_ step281077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281079⟩, step281080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120928 : Forces 13 101 11 [1,6,0,9,8,10,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192704⟩, step192705⟩, step192706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192707 : Forces 13 101 12 [1,6,0,9,8,0,4,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step192708 : Forces 13 101 12 [1,6,11,9,8,0,4,10,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step281081 : Forces 13 101 13 [1,6,0,9,8,11,4,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step281082 : Forces 13 101 13 [1,6,12,9,8,11,4,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step364273 : Forces 13 101 14 [1,6,0,9,8,11,4,10,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step364274 : Forces 13 101 14 [1,6,13,9,8,11,4,10,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step364275 : Forces 13 101 14 [1,6,0,9,8,11,4,10,12,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step281083 : Forces 13 101 13 [1,6,0,9,8,11,4,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step364273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281084 : Forces 13 101 13 [1,6,0,9,8,11,4,10,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step192709 : Forces 13 101 12 [1,6,0,9,8,11,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step281081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281083⟩, step281084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281085 : Forces 13 101 13 [1,6,0,9,8,0,4,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281086 : Forces 13 101 13 [1,6,12,9,8,0,4,10,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step364276 : Forces 13 101 14 [1,6,0,9,8,12,4,10,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step364277 : Forces 13 101 14 [1,6,13,9,8,12,4,10,11,0,2,3] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step364278 : Forces 13 101 14 [1,6,0,9,8,12,4,10,11,13,2,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step281087 : Forces 13 101 13 [1,6,0,9,8,12,4,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step364276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281088 : Forces 13 101 13 [1,6,0,9,8,0,4,10,11,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step192710 : Forces 13 101 12 [1,6,0,9,8,0,4,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step281085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281086⟩, True.intro⟩, True.intro⟩, step281087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281089 : Forces 13 101 13 [1,6,0,9,8,0,4,10,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step281090 : Forces 13 101 13 [1,6,12,9,8,0,4,10,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step281091 : Forces 13 101 13 [1,6,0,9,8,12,4,10,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step281092 : Forces 13 101 13 [1,6,0,9,8,0,4,10,12,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step192711 : Forces 13 101 12 [1,6,0,9,8,0,4,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step281089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281090⟩, True.intro⟩, True.intro⟩, step281091⟩, True.intro⟩, True.intro⟩, step281092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120929 : Forces 13 101 11 [1,6,0,9,8,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step192707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192708⟩, True.intro⟩, True.intro⟩, step192709⟩, True.intro⟩, True.intro⟩, step192710⟩, step192711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192712 : Forces 13 101 12 [1,6,0,9,8,0,4,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step192713 : Forces 13 101 12 [1,6,11,9,8,0,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step281093 : Forces 13 101 13 [1,6,0,9,8,11,4,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281094 : Forces 13 101 13 [1,6,12,9,8,11,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step364279 : Forces 13 101 14 [1,6,0,9,8,11,4,12,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step364280 : Forces 13 101 14 [1,6,13,9,8,11,4,12,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step364281 : Forces 13 101 14 [1,6,0,9,8,11,4,12,10,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step281095 : Forces 13 101 13 [1,6,0,9,8,11,4,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step364279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281096 : Forces 13 101 13 [1,6,0,9,8,11,4,0,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step192714 : Forces 13 101 12 [1,6,0,9,8,11,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step281093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281095⟩, True.intro⟩, step281096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281097 : Forces 13 101 13 [1,6,0,9,8,0,4,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281098 : Forces 13 101 13 [1,6,12,9,8,0,4,11,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step364282 : Forces 13 101 14 [1,6,0,9,8,12,4,11,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step364283 : Forces 13 101 14 [1,6,13,9,8,12,4,11,10,0,2,3] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step364284 : Forces 13 101 14 [1,6,0,9,8,12,4,11,10,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step281099 : Forces 13 101 13 [1,6,0,9,8,12,4,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step364282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281100 : Forces 13 101 13 [1,6,0,9,8,0,4,11,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step192715 : Forces 13 101 12 [1,6,0,9,8,0,4,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step281097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281098⟩, True.intro⟩, True.intro⟩, step281099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281101 : Forces 13 101 13 [1,6,0,9,8,0,4,0,10,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step281102 : Forces 13 101 13 [1,6,12,9,8,0,4,0,10,11,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step281103 : Forces 13 101 13 [1,6,0,9,8,12,4,0,10,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step281104 : Forces 13 101 13 [1,6,0,9,8,0,4,12,10,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step192716 : Forces 13 101 12 [1,6,0,9,8,0,4,0,10,11,2,3] [] Required := by
  refine splitGap ?_ step281101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281102⟩, True.intro⟩, True.intro⟩, step281103⟩, True.intro⟩, step281104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120930 : Forces 13 101 11 [1,6,0,9,8,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step192712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192713⟩, True.intro⟩, True.intro⟩, step192714⟩, True.intro⟩, step192715⟩, True.intro⟩, step192716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192717 : Forces 13 101 12 [1,6,0,9,8,0,4,0,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step192718 : Forces 13 101 12 [1,6,11,9,8,0,4,0,0,10,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step192719 : Forces 13 101 12 [1,6,0,9,8,11,4,0,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step192720 : Forces 13 101 12 [1,6,0,9,8,0,4,11,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step364285 : Forces 13 101 14 [1,6,0,9,8,0,4,0,11,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step364286 : Forces 13 101 14 [1,6,13,9,8,0,4,0,11,10,2,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a)] ?_
  decide +kernel

theorem step364287 : Forces 13 101 14 [1,6,0,9,8,13,4,0,11,10,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step364288 : Forces 13 101 14 [1,6,0,9,8,0,4,13,11,10,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step281105 : Forces 13 101 13 [1,6,0,9,8,0,4,0,11,10,2,3] [] Required := by
  refine splitGap ?_ step364285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364286⟩, True.intro⟩, True.intro⟩, step364287⟩, True.intro⟩, step364288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192721 : Forces 13 101 12 [1,6,0,9,8,0,4,0,11,10,2,3] [] Required := by
  refine advance 9 11 ?_ step281105
  decide +kernel

theorem step120931 : Forces 13 101 11 [1,6,0,9,8,0,4,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step192717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192718⟩, True.intro⟩, True.intro⟩, step192719⟩, True.intro⟩, step192720⟩, step192721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65868 : Forces 13 101 10 [1,6,0,9,8,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120927⟩, True.intro⟩, True.intro⟩, step120928⟩, True.intro⟩, step120929⟩, step120930⟩, step120931⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
