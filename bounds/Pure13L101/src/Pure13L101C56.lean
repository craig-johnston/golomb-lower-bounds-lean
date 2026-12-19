import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22795 : Forces 13 101 9 [1,2,0,6,0,0,0,0,7,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step22796 : Forces 13 101 9 [1,2,8,6,0,0,0,0,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x3262926534d11ca40a51852882942),(1,p 0x64c5249a689e3148),(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step101498 : Forces 13 101 11 [1,2,0,6,8,0,0,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step101499 : Forces 13 101 11 [1,2,10,6,8,0,0,0,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step166748 : Forces 13 101 12 [1,2,0,6,8,10,0,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step166749 : Forces 13 101 12 [1,2,11,6,8,10,0,0,7,0,4,5] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step253838 : Forces 13 101 13 [1,2,0,6,8,10,11,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253839 : Forces 13 101 13 [1,2,12,6,8,10,11,0,7,0,4,5] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step349543 : Forces 13 101 14 [1,2,0,6,8,10,11,12,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349544 : Forces 13 101 14 [1,2,13,6,8,10,11,12,7,0,4,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step349545 : Forces 13 101 14 [1,2,0,6,8,10,11,12,7,13,4,5] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step253840 : Forces 13 101 13 [1,2,0,6,8,10,11,12,7,0,4,5] [] Required := by
  refine splitGap ?_ step349543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253841 : Forces 13 101 13 [1,2,0,6,8,10,11,0,7,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step166750 : Forces 13 101 12 [1,2,0,6,8,10,11,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step253838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253840⟩, True.intro⟩, step253841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166751 : Forces 13 101 12 [1,2,0,6,8,10,0,11,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step166752 : Forces 13 101 12 [1,2,0,6,8,10,0,0,7,11,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step101500 : Forces 13 101 11 [1,2,0,6,8,10,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step166748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166750⟩, step166751⟩, True.intro⟩, step166752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166753 : Forces 13 101 12 [1,2,0,6,8,0,10,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step166754 : Forces 13 101 12 [1,2,11,6,8,0,10,0,7,0,4,5] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step253842 : Forces 13 101 13 [1,2,0,6,8,11,10,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253843 : Forces 13 101 13 [1,2,12,6,8,11,10,0,7,0,4,5] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step253844 : Forces 13 101 13 [1,2,0,6,8,11,10,12,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step253845 : Forces 13 101 13 [1,2,0,6,8,11,10,0,7,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step166755 : Forces 13 101 12 [1,2,0,6,8,11,10,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step253842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253844⟩, True.intro⟩, step253845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166756 : Forces 13 101 12 [1,2,0,6,8,0,10,11,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step166757 : Forces 13 101 12 [1,2,0,6,8,0,10,0,7,11,4,5] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step101501 : Forces 13 101 11 [1,2,0,6,8,0,10,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step166753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166754⟩, True.intro⟩, True.intro⟩, step166755⟩, True.intro⟩, step166756⟩, True.intro⟩, step166757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101502 : Forces 13 101 11 [1,2,0,6,8,0,0,10,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step101503 : Forces 13 101 11 [1,2,0,6,8,0,0,0,7,10,4,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step51248 : Forces 13 101 10 [1,2,0,6,8,0,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step101498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101499⟩, True.intro⟩, True.intro⟩, step101500⟩, step101501⟩, step101502⟩, True.intro⟩, step101503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22797 : Forces 13 101 9 [1,2,0,6,8,0,0,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51248
  decide +kernel

theorem step101504 : Forces 13 101 11 [1,2,0,6,0,8,0,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101505 : Forces 13 101 11 [1,2,10,6,0,8,0,0,7,0,4,5] [] Required := by
  refine priced 9999 [(256,p 0x19314932992730f1ca40c51862883142),(770,p 0x3262924d320e61e3148),(1025,p 0x62944d11ce61a2948),(770,p 0x4210)] ?_
  decide +kernel

theorem step166758 : Forces 13 101 12 [1,2,0,6,10,8,0,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step166759 : Forces 13 101 12 [1,2,11,6,10,8,0,0,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step253846 : Forces 13 101 13 [1,2,0,6,10,8,11,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253847 : Forces 13 101 13 [1,2,12,6,10,8,11,0,7,0,4,5] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step253848 : Forces 13 101 13 [1,2,0,6,10,8,11,12,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step253849 : Forces 13 101 13 [1,2,0,6,10,8,11,0,7,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166760 : Forces 13 101 12 [1,2,0,6,10,8,11,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step253846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253848⟩, True.intro⟩, step253849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166761 : Forces 13 101 12 [1,2,0,6,10,8,0,11,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step166762 : Forces 13 101 12 [1,2,0,6,10,8,0,0,7,11,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step101506 : Forces 13 101 11 [1,2,0,6,10,8,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step166758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166760⟩, step166761⟩, True.intro⟩, step166762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166763 : Forces 13 101 12 [1,2,0,6,0,8,10,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step166764 : Forces 13 101 12 [1,2,11,6,0,8,10,0,7,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step253850 : Forces 13 101 13 [1,2,0,6,11,8,10,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253851 : Forces 13 101 13 [1,2,12,6,11,8,10,0,7,0,4,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step253852 : Forces 13 101 13 [1,2,0,6,11,8,10,12,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step253853 : Forces 13 101 13 [1,2,0,6,11,8,10,0,7,12,4,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step166765 : Forces 13 101 12 [1,2,0,6,11,8,10,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step253850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253852⟩, True.intro⟩, step253853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166766 : Forces 13 101 12 [1,2,0,6,0,8,10,11,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step166767 : Forces 13 101 12 [1,2,0,6,0,8,10,0,7,11,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step101507 : Forces 13 101 11 [1,2,0,6,0,8,10,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step166763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166764⟩, True.intro⟩, step166765⟩, True.intro⟩, True.intro⟩, step166766⟩, True.intro⟩, step166767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166768 : Forces 13 101 12 [1,2,0,6,0,8,0,10,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166769 : Forces 13 101 12 [1,2,11,6,0,8,0,10,7,0,4,5] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step166770 : Forces 13 101 12 [1,2,0,6,11,8,0,10,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step253854 : Forces 13 101 13 [1,2,0,6,0,8,11,10,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step253855 : Forces 13 101 13 [1,2,12,6,0,8,11,10,7,0,4,5] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step349546 : Forces 13 101 14 [1,2,0,6,12,8,11,10,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349547 : Forces 13 101 14 [1,2,13,6,12,8,11,10,7,0,4,5] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step349548 : Forces 13 101 14 [1,2,0,6,12,8,11,10,7,13,4,5] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step253856 : Forces 13 101 13 [1,2,0,6,12,8,11,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step349546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253857 : Forces 13 101 13 [1,2,0,6,0,8,11,10,7,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step166771 : Forces 13 101 12 [1,2,0,6,0,8,11,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step253854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253855⟩, True.intro⟩, step253856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166772 : Forces 13 101 12 [1,2,0,6,0,8,0,10,7,11,4,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step101508 : Forces 13 101 11 [1,2,0,6,0,8,0,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step166768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166769⟩, True.intro⟩, step166770⟩, True.intro⟩, step166771⟩, True.intro⟩, True.intro⟩, step166772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101509 : Forces 13 101 11 [1,2,0,6,0,8,0,0,7,10,4,5] [] Required := by
  refine priced 10002 [(1250,p 0x5d320e61e314824418820c2),(417,p 0x4d11ce61e314824418820c2),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step51249 : Forces 13 101 10 [1,2,0,6,0,8,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step101504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101505⟩, True.intro⟩, step101506⟩, True.intro⟩, step101507⟩, step101508⟩, True.intro⟩, step101509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22798 : Forces 13 101 9 [1,2,0,6,0,8,0,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51249
  decide +kernel

theorem step101510 : Forces 13 101 11 [1,2,0,6,0,0,8,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step101511 : Forces 13 101 11 [1,2,10,6,0,0,8,0,7,0,4,5] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step166773 : Forces 13 101 12 [1,2,0,6,10,0,8,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step166774 : Forces 13 101 12 [1,2,11,6,10,0,8,0,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step253858 : Forces 13 101 13 [1,2,0,6,10,11,8,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253859 : Forces 13 101 13 [1,2,12,6,10,11,8,0,7,0,4,5] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step253860 : Forces 13 101 13 [1,2,0,6,10,11,8,12,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step253861 : Forces 13 101 13 [1,2,0,6,10,11,8,0,7,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step166775 : Forces 13 101 12 [1,2,0,6,10,11,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step253858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253860⟩, True.intro⟩, step253861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253862 : Forces 13 101 13 [1,2,0,6,10,0,8,11,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step253863 : Forces 13 101 13 [1,2,12,6,10,0,8,11,7,0,4,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step349549 : Forces 13 101 14 [1,2,0,6,10,12,8,11,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349550 : Forces 13 101 14 [1,2,13,6,10,12,8,11,7,0,4,5] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step349551 : Forces 13 101 14 [1,2,0,6,10,12,8,11,7,13,4,5] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step253864 : Forces 13 101 13 [1,2,0,6,10,12,8,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step349549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253865 : Forces 13 101 13 [1,2,0,6,10,0,8,11,7,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166776 : Forces 13 101 12 [1,2,0,6,10,0,8,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step253862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253863⟩, True.intro⟩, True.intro⟩, step253864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253866 : Forces 13 101 13 [1,2,0,6,10,0,8,0,7,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step253867 : Forces 13 101 13 [1,2,12,6,10,0,8,0,7,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step253868 : Forces 13 101 13 [1,2,0,6,10,12,8,0,7,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step253869 : Forces 13 101 13 [1,2,0,6,10,0,8,12,7,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step166777 : Forces 13 101 12 [1,2,0,6,10,0,8,0,7,11,4,5] [] Required := by
  refine splitGap ?_ step253866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253867⟩, True.intro⟩, True.intro⟩, step253868⟩, True.intro⟩, step253869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101512 : Forces 13 101 11 [1,2,0,6,10,0,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step166773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166774⟩, True.intro⟩, True.intro⟩, step166775⟩, True.intro⟩, step166776⟩, True.intro⟩, step166777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166778 : Forces 13 101 12 [1,2,0,6,0,10,8,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step166779 : Forces 13 101 12 [1,2,11,6,0,10,8,0,7,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step253870 : Forces 13 101 13 [1,2,0,6,11,10,8,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253871 : Forces 13 101 13 [1,2,12,6,11,10,8,0,7,0,4,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step253872 : Forces 13 101 13 [1,2,0,6,11,10,8,12,7,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step253873 : Forces 13 101 13 [1,2,0,6,11,10,8,0,7,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step166780 : Forces 13 101 12 [1,2,0,6,11,10,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step253870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253872⟩, True.intro⟩, step253873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166781 : Forces 13 101 12 [1,2,0,6,0,10,8,11,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step166782 : Forces 13 101 12 [1,2,0,6,0,10,8,0,7,11,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step101513 : Forces 13 101 11 [1,2,0,6,0,10,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step166778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166779⟩, True.intro⟩, step166780⟩, True.intro⟩, True.intro⟩, step166781⟩, True.intro⟩, step166782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166783 : Forces 13 101 12 [1,2,0,6,0,0,8,10,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step166784 : Forces 13 101 12 [1,2,11,6,0,0,8,10,7,0,4,5] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step166785 : Forces 13 101 12 [1,2,0,6,11,0,8,10,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step253874 : Forces 13 101 13 [1,2,0,6,0,11,8,10,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step253875 : Forces 13 101 13 [1,2,12,6,0,11,8,10,7,0,4,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step253876 : Forces 13 101 13 [1,2,0,6,12,11,8,10,7,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step253877 : Forces 13 101 13 [1,2,0,6,0,11,8,10,7,12,4,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step166786 : Forces 13 101 12 [1,2,0,6,0,11,8,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step253874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253875⟩, True.intro⟩, step253876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166787 : Forces 13 101 12 [1,2,0,6,0,0,8,10,7,11,4,5] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step101514 : Forces 13 101 11 [1,2,0,6,0,0,8,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step166783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166784⟩, True.intro⟩, step166785⟩, step166786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101515 : Forces 13 101 11 [1,2,0,6,0,0,8,0,7,10,4,5] [] Required := by
  refine priced 10002 [(833,p 0x5c941c89e314824418820c2),(834,p 0x54941c79e314824418820c2),(833,p 0x1a294a)] ?_
  decide +kernel

theorem step51250 : Forces 13 101 10 [1,2,0,6,0,0,8,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step101510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101511⟩, True.intro⟩, step101512⟩, step101513⟩, True.intro⟩, step101514⟩, True.intro⟩, step101515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22799 : Forces 13 101 9 [1,2,0,6,0,0,8,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51250
  decide +kernel

theorem step101516 : Forces 13 101 11 [1,2,0,6,0,0,0,8,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step101517 : Forces 13 101 11 [1,2,10,6,0,0,0,8,7,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step101518 : Forces 13 101 11 [1,2,0,6,10,0,0,8,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step166788 : Forces 13 101 12 [1,2,0,6,0,10,0,8,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166789 : Forces 13 101 12 [1,2,11,6,0,10,0,8,7,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step166790 : Forces 13 101 12 [1,2,0,6,11,10,0,8,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step253878 : Forces 13 101 13 [1,2,0,6,0,10,11,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step253879 : Forces 13 101 13 [1,2,12,6,0,10,11,8,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step349552 : Forces 13 101 14 [1,2,0,6,12,10,11,8,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349553 : Forces 13 101 14 [1,2,13,6,12,10,11,8,7,0,4,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step349554 : Forces 13 101 14 [1,2,0,6,12,10,11,8,7,13,4,5] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step253880 : Forces 13 101 13 [1,2,0,6,12,10,11,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step349552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253881 : Forces 13 101 13 [1,2,0,6,0,10,11,8,7,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step166791 : Forces 13 101 12 [1,2,0,6,0,10,11,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step253878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253879⟩, True.intro⟩, step253880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166792 : Forces 13 101 12 [1,2,0,6,0,10,0,8,7,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101519 : Forces 13 101 11 [1,2,0,6,0,10,0,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step166788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166789⟩, True.intro⟩, step166790⟩, True.intro⟩, step166791⟩, True.intro⟩, True.intro⟩, step166792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166793 : Forces 13 101 12 [1,2,0,6,0,0,10,8,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step166794 : Forces 13 101 12 [1,2,11,6,0,0,10,8,7,0,4,5] [] Required := by
  refine priced 3 [(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step166795 : Forces 13 101 12 [1,2,0,6,11,0,10,8,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step253882 : Forces 13 101 13 [1,2,0,6,0,11,10,8,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step253883 : Forces 13 101 13 [1,2,12,6,0,11,10,8,7,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step253884 : Forces 13 101 13 [1,2,0,6,12,11,10,8,7,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step253885 : Forces 13 101 13 [1,2,0,6,0,11,10,8,7,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step166796 : Forces 13 101 12 [1,2,0,6,0,11,10,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step253882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253883⟩, True.intro⟩, step253884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166797 : Forces 13 101 12 [1,2,0,6,0,0,10,8,7,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101520 : Forces 13 101 11 [1,2,0,6,0,0,10,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step166793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166794⟩, True.intro⟩, step166795⟩, step166796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101521 : Forces 13 101 11 [1,2,0,6,0,0,0,8,7,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step51251 : Forces 13 101 10 [1,2,0,6,0,0,0,8,7,0,4,5] [] Required := by
  refine splitGap ?_ step101516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101517⟩, True.intro⟩, step101518⟩, step101519⟩, step101520⟩, True.intro⟩, True.intro⟩, step101521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22800 : Forces 13 101 9 [1,2,0,6,0,0,0,8,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51251
  decide +kernel

theorem step22801 : Forces 13 101 9 [1,2,0,6,0,0,0,0,7,8,4,5] [] Required := by
  refine priced 9998 [(370,p 0xba689e39482c518828c2),(741,p 0xba689e314824418820c2),(370,p 0xba679e314824418820c2),(1112,p 0x79a294a)] ?_
  decide +kernel

theorem step10627 : Forces 13 101 8 [1,2,0,6,0,0,0,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step22795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22796⟩, True.intro⟩, step22797⟩, step22798⟩, step22799⟩, step22800⟩, True.intro⟩, step22801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22802 : Forces 13 101 9 [1,2,0,6,0,0,0,0,0,7,4,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step22803 : Forces 13 101 9 [1,2,8,6,0,0,0,0,0,7,4,5] [] Required := by
  refine collision 1 4 9 12 16 ?_
  decide +kernel

theorem step22804 : Forces 13 101 9 [1,2,0,6,8,0,0,0,0,7,4,5] [] Required := by
  refine priced 9 [(1,p 0x195d344731439882c518828c2),(1,p 0x2689e318c),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step22805 : Forces 13 101 9 [1,2,0,6,0,8,0,0,0,7,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step101522 : Forces 13 101 11 [1,2,0,6,0,0,8,0,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step101523 : Forces 13 101 11 [1,2,10,6,0,0,8,0,0,7,4,5] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step101524 : Forces 13 101 11 [1,2,0,6,10,0,8,0,0,7,4,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step253886 : Forces 13 101 13 [1,2,0,6,0,10,8,0,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step253887 : Forces 13 101 13 [1,2,12,6,0,10,8,0,0,7,4,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step253888 : Forces 13 101 13 [1,2,0,6,12,10,8,0,0,7,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step349555 : Forces 13 101 14 [1,2,0,6,0,10,8,12,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349556 : Forces 13 101 14 [1,2,13,6,0,10,8,12,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404171 : Forces 13 101 15 [1,2,0,6,13,10,8,12,0,7,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404172 : Forces 13 101 15 [1,2,14,6,13,10,8,12,0,7,4,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404173 : Forces 13 101 15 [1,2,0,6,13,10,8,12,14,7,4,5] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step349557 : Forces 13 101 14 [1,2,0,6,13,10,8,12,0,7,4,5] [] Required := by
  refine splitGap ?_ step404171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349558 : Forces 13 101 14 [1,2,0,6,0,10,8,12,13,7,4,5] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step253889 : Forces 13 101 13 [1,2,0,6,0,10,8,12,0,7,4,5] [] Required := by
  refine splitGap ?_ step349555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349556⟩, True.intro⟩, step349557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253890 : Forces 13 101 13 [1,2,0,6,0,10,8,0,12,7,4,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step166798 : Forces 13 101 12 [1,2,0,6,0,10,8,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step253886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253887⟩, True.intro⟩, step253888⟩, True.intro⟩, True.intro⟩, step253889⟩, step253890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101525 : Forces 13 101 11 [1,2,0,6,0,10,8,0,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step166798
  decide +kernel

theorem step253891 : Forces 13 101 13 [1,2,0,6,0,0,8,10,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step253892 : Forces 13 101 13 [1,2,12,6,0,0,8,10,0,7,4,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step253893 : Forces 13 101 13 [1,2,0,6,12,0,8,10,0,7,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step349559 : Forces 13 101 14 [1,2,0,6,0,12,8,10,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349560 : Forces 13 101 14 [1,2,13,6,0,12,8,10,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404174 : Forces 13 101 15 [1,2,0,6,13,12,8,10,0,7,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404175 : Forces 13 101 15 [1,2,14,6,13,12,8,10,0,7,4,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404176 : Forces 13 101 15 [1,2,0,6,13,12,8,10,14,7,4,5] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step349561 : Forces 13 101 14 [1,2,0,6,13,12,8,10,0,7,4,5] [] Required := by
  refine splitGap ?_ step404174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349562 : Forces 13 101 14 [1,2,0,6,0,12,8,10,13,7,4,5] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step253894 : Forces 13 101 13 [1,2,0,6,0,12,8,10,0,7,4,5] [] Required := by
  refine splitGap ?_ step349559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349560⟩, True.intro⟩, step349561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253895 : Forces 13 101 13 [1,2,0,6,0,0,8,10,12,7,4,5] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step166799 : Forces 13 101 12 [1,2,0,6,0,0,8,10,0,7,4,5] [] Required := by
  refine splitGap ?_ step253891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253892⟩, True.intro⟩, step253893⟩, step253894⟩, True.intro⟩, True.intro⟩, step253895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101526 : Forces 13 101 11 [1,2,0,6,0,0,8,10,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step166799
  decide +kernel

theorem step101527 : Forces 13 101 11 [1,2,0,6,0,0,8,0,10,7,4,5] [] Required := by
  refine priced 10002 [(833,p 0x5c941c89e314824418820c2),(834,p 0x54941c79e314824418820c2),(833,p 0x1a294a)] ?_
  decide +kernel

theorem step51252 : Forces 13 101 10 [1,2,0,6,0,0,8,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step101522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101523⟩, True.intro⟩, step101524⟩, step101525⟩, True.intro⟩, step101526⟩, step101527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22806 : Forces 13 101 9 [1,2,0,6,0,0,8,0,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step51252
  decide +kernel

theorem step101528 : Forces 13 101 11 [1,2,0,6,0,0,0,8,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step101529 : Forces 13 101 11 [1,2,10,6,0,0,0,8,0,7,4,5] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step101530 : Forces 13 101 11 [1,2,0,6,10,0,0,8,0,7,4,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step101531 : Forces 13 101 11 [1,2,0,6,0,10,0,8,0,7,4,5] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step253896 : Forces 13 101 13 [1,2,0,6,0,0,10,8,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step253897 : Forces 13 101 13 [1,2,12,6,0,0,10,8,0,7,4,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step253898 : Forces 13 101 13 [1,2,0,6,12,0,10,8,0,7,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step349563 : Forces 13 101 14 [1,2,0,6,0,12,10,8,0,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349564 : Forces 13 101 14 [1,2,13,6,0,12,10,8,0,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404177 : Forces 13 101 15 [1,2,0,6,13,12,10,8,0,7,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404178 : Forces 13 101 15 [1,2,14,6,13,12,10,8,0,7,4,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404179 : Forces 13 101 15 [1,2,0,6,13,12,10,8,14,7,4,5] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step349565 : Forces 13 101 14 [1,2,0,6,13,12,10,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step404177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349566 : Forces 13 101 14 [1,2,0,6,0,12,10,8,13,7,4,5] [] Required := by
  refine priced 9999 [(1304,p 0x1e314824418820c2),(435,p 0x16294824418818c2),(2609,p 0x294a)] ?_
  decide +kernel

theorem step253899 : Forces 13 101 13 [1,2,0,6,0,12,10,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step349563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349564⟩, True.intro⟩, step349565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253900 : Forces 13 101 13 [1,2,0,6,0,0,10,8,12,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step166800 : Forces 13 101 12 [1,2,0,6,0,0,10,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step253896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253897⟩, True.intro⟩, step253898⟩, step253899⟩, True.intro⟩, True.intro⟩, step253900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101532 : Forces 13 101 11 [1,2,0,6,0,0,10,8,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step166800
  decide +kernel

theorem step101533 : Forces 13 101 11 [1,2,0,6,0,0,0,8,10,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step51253 : Forces 13 101 10 [1,2,0,6,0,0,0,8,0,7,4,5] [] Required := by
  refine splitGap ?_ step101528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101529⟩, True.intro⟩, step101530⟩, step101531⟩, step101532⟩, True.intro⟩, step101533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22807 : Forces 13 101 9 [1,2,0,6,0,0,0,8,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step51253
  decide +kernel

theorem step22808 : Forces 13 101 9 [1,2,0,6,0,0,0,0,8,7,4,5] [] Required := by
  refine priced 9998 [(370,p 0xba689e39482c518828c2),(741,p 0xba689e314824418820c2),(370,p 0xba679e314824418820c2),(1112,p 0x79a294a)] ?_
  decide +kernel

theorem step10628 : Forces 13 101 8 [1,2,0,6,0,0,0,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step22802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22803⟩, True.intro⟩, step22804⟩, step22805⟩, step22806⟩, step22807⟩, step22808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10629 : Forces 13 101 8 [1,2,0,0,6,0,0,0,0,0,4,5] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step10630 : Forces 13 101 8 [1,2,7,0,6,0,0,0,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step10631 : Forces 13 101 8 [1,2,0,7,6,0,0,0,0,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x6595d344831439882c518828c2),(1,p 0xaa689e318c)] ?_
  decide +kernel

end Pure13L101
