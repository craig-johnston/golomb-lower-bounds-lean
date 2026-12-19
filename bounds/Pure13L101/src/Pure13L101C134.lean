import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23873 : Forces 13 101 9 [1,2,0,0,7,0,5,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step23874 : Forces 13 101 9 [1,2,8,0,7,0,5,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step53364 : Forces 13 101 10 [1,2,0,8,7,0,5,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step53365 : Forces 13 101 10 [1,2,9,8,7,0,5,0,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step169860 : Forces 13 101 12 [1,2,0,8,7,9,5,0,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step169861 : Forces 13 101 12 [1,2,11,8,7,9,5,0,0,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step169862 : Forces 13 101 12 [1,2,0,8,7,9,5,11,0,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step257604 : Forces 13 101 13 [1,2,0,8,7,9,5,0,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257605 : Forces 13 101 13 [1,2,12,8,7,9,5,0,11,0,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257606 : Forces 13 101 13 [1,2,0,8,7,9,5,12,11,0,6,4] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step257607 : Forces 13 101 13 [1,2,0,8,7,9,5,0,11,12,6,4] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step169863 : Forces 13 101 12 [1,2,0,8,7,9,5,0,11,0,6,4] [] Required := by
  refine splitGap ?_ step257604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257606⟩, True.intro⟩, step257607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169864 : Forces 13 101 12 [1,2,0,8,7,9,5,0,0,11,6,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step104378 : Forces 13 101 11 [1,2,0,8,7,9,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step169860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169862⟩, step169863⟩, step169864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53366 : Forces 13 101 10 [1,2,0,8,7,9,5,0,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104378
  decide +kernel

theorem step169865 : Forces 13 101 12 [1,2,0,8,7,0,5,9,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step169866 : Forces 13 101 12 [1,2,11,8,7,0,5,9,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step257608 : Forces 13 101 13 [1,2,0,8,7,11,5,9,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step257609 : Forces 13 101 13 [1,2,12,8,7,11,5,9,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step257610 : Forces 13 101 13 [1,2,0,8,7,11,5,9,12,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step257611 : Forces 13 101 13 [1,2,0,8,7,11,5,9,0,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step169867 : Forces 13 101 12 [1,2,0,8,7,11,5,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step257608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257610⟩, step257611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169868 : Forces 13 101 12 [1,2,0,8,7,0,5,9,11,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step257612 : Forces 13 101 13 [1,2,0,8,7,0,5,9,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257613 : Forces 13 101 13 [1,2,12,8,7,0,5,9,0,11,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step257614 : Forces 13 101 13 [1,2,0,8,7,12,5,9,0,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step257615 : Forces 13 101 13 [1,2,0,8,7,0,5,9,12,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step169869 : Forces 13 101 12 [1,2,0,8,7,0,5,9,0,11,6,4] [] Required := by
  refine splitGap ?_ step257612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257613⟩, True.intro⟩, True.intro⟩, step257614⟩, True.intro⟩, True.intro⟩, step257615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104379 : Forces 13 101 11 [1,2,0,8,7,0,5,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step169865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169866⟩, True.intro⟩, True.intro⟩, step169867⟩, True.intro⟩, True.intro⟩, step169868⟩, step169869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53367 : Forces 13 101 10 [1,2,0,8,7,0,5,9,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104379
  decide +kernel

theorem step169870 : Forces 13 101 12 [1,2,0,8,7,0,5,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step169871 : Forces 13 101 12 [1,2,11,8,7,0,5,0,9,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step257616 : Forces 13 101 13 [1,2,0,8,7,11,5,0,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257617 : Forces 13 101 13 [1,2,12,8,7,11,5,0,9,0,6,4] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step257618 : Forces 13 101 13 [1,2,0,8,7,11,5,12,9,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step257619 : Forces 13 101 13 [1,2,0,8,7,11,5,0,9,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step169872 : Forces 13 101 12 [1,2,0,8,7,11,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step257616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257618⟩, True.intro⟩, step257619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169873 : Forces 13 101 12 [1,2,0,8,7,0,5,11,9,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step257620 : Forces 13 101 13 [1,2,0,8,7,0,5,0,9,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257621 : Forces 13 101 13 [1,2,12,8,7,0,5,0,9,11,6,4] [] Required := by
  refine collision 0 5 8 12 30 ?_
  decide +kernel

theorem step257622 : Forces 13 101 13 [1,2,0,8,7,12,5,0,9,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step257623 : Forces 13 101 13 [1,2,0,8,7,0,5,12,9,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step169874 : Forces 13 101 12 [1,2,0,8,7,0,5,0,9,11,6,4] [] Required := by
  refine splitGap ?_ step257620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257621⟩, True.intro⟩, True.intro⟩, step257622⟩, True.intro⟩, step257623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104380 : Forces 13 101 11 [1,2,0,8,7,0,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step169870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169871⟩, True.intro⟩, True.intro⟩, step169872⟩, True.intro⟩, step169873⟩, True.intro⟩, step169874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53368 : Forces 13 101 10 [1,2,0,8,7,0,5,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104380
  decide +kernel

theorem step53369 : Forces 13 101 10 [1,2,0,8,7,0,5,0,0,9,6,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step23875 : Forces 13 101 9 [1,2,0,8,7,0,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step53364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53365⟩, True.intro⟩, True.intro⟩, step53366⟩, True.intro⟩, step53367⟩, step53368⟩, step53369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53370 : Forces 13 101 10 [1,2,0,0,7,8,5,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step53371 : Forces 13 101 10 [1,2,9,0,7,8,5,0,0,0,6,4] [] Required := by
  refine priced 4 [(1,p 0x6534c841c2908),(1,p 0x154c84202908)] ?_
  decide +kernel

theorem step169875 : Forces 13 101 12 [1,2,0,9,7,8,5,0,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step169876 : Forces 13 101 12 [1,2,11,9,7,8,5,0,0,0,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step169877 : Forces 13 101 12 [1,2,0,9,7,8,5,11,0,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step257624 : Forces 13 101 13 [1,2,0,9,7,8,5,0,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257625 : Forces 13 101 13 [1,2,12,9,7,8,5,0,11,0,6,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step257626 : Forces 13 101 13 [1,2,0,9,7,8,5,12,11,0,6,4] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step257627 : Forces 13 101 13 [1,2,0,9,7,8,5,0,11,12,6,4] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step169878 : Forces 13 101 12 [1,2,0,9,7,8,5,0,11,0,6,4] [] Required := by
  refine splitGap ?_ step257624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257626⟩, True.intro⟩, step257627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257628 : Forces 13 101 13 [1,2,0,9,7,8,5,0,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step257629 : Forces 13 101 13 [1,2,12,9,7,8,5,0,0,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step257630 : Forces 13 101 13 [1,2,0,9,7,8,5,12,0,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step257631 : Forces 13 101 13 [1,2,0,9,7,8,5,0,12,11,6,4] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step169879 : Forces 13 101 12 [1,2,0,9,7,8,5,0,0,11,6,4] [] Required := by
  refine splitGap ?_ step257628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257630⟩, step257631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104381 : Forces 13 101 11 [1,2,0,9,7,8,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step169875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169877⟩, step169878⟩, step169879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53372 : Forces 13 101 10 [1,2,0,9,7,8,5,0,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104381
  decide +kernel

theorem step53373 : Forces 13 101 10 [1,2,0,0,7,8,5,9,0,0,6,4] [] Required := by
  refine priced 10006 [(417,p 0x1964c4a0624e2d261492933c718838c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step169880 : Forces 13 101 12 [1,2,0,0,7,8,5,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step169881 : Forces 13 101 12 [1,2,11,0,7,8,5,0,9,0,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step257632 : Forces 13 101 13 [1,2,0,11,7,8,5,0,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257633 : Forces 13 101 13 [1,2,12,11,7,8,5,0,9,0,6,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step257634 : Forces 13 101 13 [1,2,0,11,7,8,5,12,9,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step257635 : Forces 13 101 13 [1,2,0,11,7,8,5,0,9,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step169882 : Forces 13 101 12 [1,2,0,11,7,8,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step257632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257634⟩, True.intro⟩, step257635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169883 : Forces 13 101 12 [1,2,0,0,7,8,5,11,9,0,6,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step169884 : Forces 13 101 12 [1,2,0,0,7,8,5,0,9,11,6,4] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step104382 : Forces 13 101 11 [1,2,0,0,7,8,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step169880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169881⟩, step169882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169883⟩, True.intro⟩, step169884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53374 : Forces 13 101 10 [1,2,0,0,7,8,5,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104382
  decide +kernel

theorem step53375 : Forces 13 101 10 [1,2,0,0,7,8,5,0,0,9,6,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step23876 : Forces 13 101 9 [1,2,0,0,7,8,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step53370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53371⟩, step53372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53373⟩, step53374⟩, step53375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53376 : Forces 13 101 10 [1,2,0,0,7,0,5,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step53377 : Forces 13 101 10 [1,2,9,0,7,0,5,8,0,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step169885 : Forces 13 101 12 [1,2,0,9,7,0,5,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step169886 : Forces 13 101 12 [1,2,11,9,7,0,5,8,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step169887 : Forces 13 101 12 [1,2,0,9,7,11,5,8,0,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step169888 : Forces 13 101 12 [1,2,0,9,7,0,5,8,11,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step257636 : Forces 13 101 13 [1,2,0,9,7,0,5,8,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257637 : Forces 13 101 13 [1,2,12,9,7,0,5,8,0,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step257638 : Forces 13 101 13 [1,2,0,9,7,12,5,8,0,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step257639 : Forces 13 101 13 [1,2,0,9,7,0,5,8,12,11,6,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step169889 : Forces 13 101 12 [1,2,0,9,7,0,5,8,0,11,6,4] [] Required := by
  refine splitGap ?_ step257636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257637⟩, True.intro⟩, True.intro⟩, step257638⟩, True.intro⟩, True.intro⟩, step257639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104383 : Forces 13 101 11 [1,2,0,9,7,0,5,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step169885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169886⟩, True.intro⟩, True.intro⟩, step169887⟩, True.intro⟩, True.intro⟩, step169888⟩, step169889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53378 : Forces 13 101 10 [1,2,0,9,7,0,5,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104383
  decide +kernel

theorem step169890 : Forces 13 101 12 [1,2,0,0,7,9,5,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step169891 : Forces 13 101 12 [1,2,11,0,7,9,5,8,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step257640 : Forces 13 101 13 [1,2,0,11,7,9,5,8,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step257641 : Forces 13 101 13 [1,2,12,11,7,9,5,8,0,0,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257642 : Forces 13 101 13 [1,2,0,11,7,9,5,8,12,0,6,4] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step257643 : Forces 13 101 13 [1,2,0,11,7,9,5,8,0,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step169892 : Forces 13 101 12 [1,2,0,11,7,9,5,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step257640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257642⟩, step257643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169893 : Forces 13 101 12 [1,2,0,0,7,9,5,8,11,0,6,4] [] Required := by
  refine priced 10006 [(417,p 0xc98a48c520628e2d4614a2933c718838c2),(1250,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step169894 : Forces 13 101 12 [1,2,0,0,7,9,5,8,0,11,6,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step104384 : Forces 13 101 11 [1,2,0,0,7,9,5,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step169890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169891⟩, step169892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169893⟩, step169894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53379 : Forces 13 101 10 [1,2,0,0,7,9,5,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104384
  decide +kernel

theorem step169895 : Forces 13 101 12 [1,2,0,0,7,0,5,8,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step169896 : Forces 13 101 12 [1,2,11,0,7,0,5,8,9,0,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step169897 : Forces 13 101 12 [1,2,0,11,7,0,5,8,9,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step257644 : Forces 13 101 13 [1,2,0,0,7,11,5,8,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step257645 : Forces 13 101 13 [1,2,12,0,7,11,5,8,9,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step257646 : Forces 13 101 13 [1,2,0,12,7,11,5,8,9,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step257647 : Forces 13 101 13 [1,2,0,0,7,11,5,8,9,12,6,4] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step169898 : Forces 13 101 12 [1,2,0,0,7,11,5,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step257644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257645⟩, step257646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169899 : Forces 13 101 12 [1,2,0,0,7,0,5,8,9,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step104385 : Forces 13 101 11 [1,2,0,0,7,0,5,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step169895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169896⟩, step169897⟩, True.intro⟩, step169898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53380 : Forces 13 101 10 [1,2,0,0,7,0,5,8,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104385
  decide +kernel

theorem step169900 : Forces 13 101 12 [1,2,0,0,7,0,5,8,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step169901 : Forces 13 101 12 [1,2,11,0,7,0,5,8,0,9,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step257648 : Forces 13 101 13 [1,2,0,11,7,0,5,8,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257649 : Forces 13 101 13 [1,2,12,11,7,0,5,8,0,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step257650 : Forces 13 101 13 [1,2,0,11,7,12,5,8,0,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step257651 : Forces 13 101 13 [1,2,0,11,7,0,5,8,12,9,6,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step169902 : Forces 13 101 12 [1,2,0,11,7,0,5,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step257648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257649⟩, True.intro⟩, True.intro⟩, step257650⟩, True.intro⟩, True.intro⟩, step257651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257652 : Forces 13 101 13 [1,2,0,0,7,11,5,8,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step257653 : Forces 13 101 13 [1,2,12,0,7,11,5,8,0,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step257654 : Forces 13 101 13 [1,2,0,12,7,11,5,8,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step257655 : Forces 13 101 13 [1,2,0,0,7,11,5,8,12,9,6,4] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step169903 : Forces 13 101 12 [1,2,0,0,7,11,5,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step257652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257653⟩, step257654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169904 : Forces 13 101 12 [1,2,0,0,7,0,5,8,11,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step104386 : Forces 13 101 11 [1,2,0,0,7,0,5,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step169900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169901⟩, step169902⟩, True.intro⟩, step169903⟩, True.intro⟩, True.intro⟩, step169904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53381 : Forces 13 101 10 [1,2,0,0,7,0,5,8,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step104386
  decide +kernel

theorem step23877 : Forces 13 101 9 [1,2,0,0,7,0,5,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step53376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53377⟩, step53378⟩, True.intro⟩, step53379⟩, True.intro⟩, True.intro⟩, step53380⟩, step53381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53382 : Forces 13 101 10 [1,2,0,0,7,0,5,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step350646 : Forces 13 101 14 [1,2,9,0,7,0,5,0,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step350647 : Forces 13 101 14 [1,2,9,13,7,0,5,0,8,0,6,4] [] Required := by
  refine priced 10002 [(1667,p 0xc98a49325071e398a),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step404687 : Forces 13 101 15 [1,2,9,0,7,13,5,0,8,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404688 : Forces 13 101 15 [1,2,9,14,7,13,5,0,8,0,6,4] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step432541 : Forces 13 101 16 [1,2,9,0,7,13,5,14,8,0,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432542 : Forces 13 101 16 [1,2,9,15,7,13,5,14,8,0,6,4] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step432543 : Forces 13 101 16 [1,2,9,0,7,13,5,14,8,15,6,4] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step404689 : Forces 13 101 15 [1,2,9,0,7,13,5,14,8,0,6,4] [] Required := by
  refine splitGap ?_ step432541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404690 : Forces 13 101 15 [1,2,9,0,7,13,5,0,8,14,6,4] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step350648 : Forces 13 101 14 [1,2,9,0,7,13,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step404687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404689⟩, True.intro⟩, step404690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404691 : Forces 13 101 15 [1,2,9,0,7,0,5,13,8,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step404692 : Forces 13 101 15 [1,2,9,14,7,0,5,13,8,0,6,4] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step404693 : Forces 13 101 15 [1,2,9,0,7,14,5,13,8,0,6,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step432544 : Forces 13 101 16 [1,2,9,0,7,0,5,13,8,14,6,4] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step432545 : Forces 13 101 16 [1,2,9,15,7,0,5,13,8,14,6,4] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step432546 : Forces 13 101 16 [1,2,9,0,7,15,5,13,8,14,6,4] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step404694 : Forces 13 101 15 [1,2,9,0,7,0,5,13,8,14,6,4] [] Required := by
  refine splitGap ?_ step432544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432545⟩, True.intro⟩, step432546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350649 : Forces 13 101 14 [1,2,9,0,7,0,5,13,8,0,6,4] [] Required := by
  refine splitGap ?_ step404691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404692⟩, True.intro⟩, step404693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404695 : Forces 13 101 15 [1,2,9,0,7,0,5,0,8,13,6,4] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step404696 : Forces 13 101 15 [1,2,9,14,7,0,5,0,8,13,6,4] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step404697 : Forces 13 101 15 [1,2,9,0,7,14,5,0,8,13,6,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step404698 : Forces 13 101 15 [1,2,9,0,7,0,5,14,8,13,6,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step350650 : Forces 13 101 14 [1,2,9,0,7,0,5,0,8,13,6,4] [] Required := by
  refine splitGap ?_ step404695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404696⟩, True.intro⟩, step404697⟩, True.intro⟩, step404698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257656 : Forces 13 101 13 [1,2,9,0,7,0,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step350646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step350647⟩, True.intro⟩, step350648⟩, True.intro⟩, step350649⟩, True.intro⟩, step350650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169905 : Forces 13 101 12 [1,2,9,0,7,0,5,0,8,0,6,4] [] Required := by
  refine advance 0 3 ?_ step257656
  decide +kernel

theorem step104387 : Forces 13 101 11 [1,2,9,0,7,0,5,0,8,0,6,4] [] Required := by
  refine advance 1 3 ?_ step169905
  decide +kernel

theorem step53383 : Forces 13 101 10 [1,2,9,0,7,0,5,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104387
  decide +kernel

theorem step169906 : Forces 13 101 12 [1,2,0,9,7,0,5,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step169907 : Forces 13 101 12 [1,2,11,9,7,0,5,0,8,0,6,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step169908 : Forces 13 101 12 [1,2,0,9,7,11,5,0,8,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step169909 : Forces 13 101 12 [1,2,0,9,7,0,5,11,8,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step257657 : Forces 13 101 13 [1,2,0,9,7,0,5,0,8,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257658 : Forces 13 101 13 [1,2,12,9,7,0,5,0,8,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step257659 : Forces 13 101 13 [1,2,0,9,7,12,5,0,8,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step257660 : Forces 13 101 13 [1,2,0,9,7,0,5,12,8,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step169910 : Forces 13 101 12 [1,2,0,9,7,0,5,0,8,11,6,4] [] Required := by
  refine splitGap ?_ step257657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257658⟩, True.intro⟩, True.intro⟩, step257659⟩, True.intro⟩, step257660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104388 : Forces 13 101 11 [1,2,0,9,7,0,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step169906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169907⟩, True.intro⟩, True.intro⟩, step169908⟩, True.intro⟩, step169909⟩, True.intro⟩, step169910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53384 : Forces 13 101 10 [1,2,0,9,7,0,5,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104388
  decide +kernel

theorem step169911 : Forces 13 101 12 [1,2,0,0,7,9,5,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step169912 : Forces 13 101 12 [1,2,11,0,7,9,5,0,8,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step257661 : Forces 13 101 13 [1,2,0,11,7,9,5,0,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257662 : Forces 13 101 13 [1,2,12,11,7,9,5,0,8,0,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257663 : Forces 13 101 13 [1,2,0,11,7,9,5,12,8,0,6,4] [] Required := by
  refine priced 10005 [(444,p 0x326292314818a38c518528a3c718838c2),(223,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step257664 : Forces 13 101 13 [1,2,0,11,7,9,5,0,8,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step169913 : Forces 13 101 12 [1,2,0,11,7,9,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step257661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257663⟩, True.intro⟩, step257664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169914 : Forces 13 101 12 [1,2,0,0,7,9,5,11,8,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step169915 : Forces 13 101 12 [1,2,0,0,7,9,5,0,8,11,6,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step104389 : Forces 13 101 11 [1,2,0,0,7,9,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step169911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169912⟩, step169913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169914⟩, True.intro⟩, step169915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53385 : Forces 13 101 10 [1,2,0,0,7,9,5,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104389
  decide +kernel

theorem step169916 : Forces 13 101 12 [1,2,0,0,7,0,5,9,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step169917 : Forces 13 101 12 [1,2,11,0,7,0,5,9,8,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step169918 : Forces 13 101 12 [1,2,0,11,7,0,5,9,8,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step257665 : Forces 13 101 13 [1,2,0,0,7,11,5,9,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step257666 : Forces 13 101 13 [1,2,12,0,7,11,5,9,8,0,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step257667 : Forces 13 101 13 [1,2,0,12,7,11,5,9,8,0,6,4] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step257668 : Forces 13 101 13 [1,2,0,0,7,11,5,9,8,12,6,4] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step169919 : Forces 13 101 12 [1,2,0,0,7,11,5,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step257665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257666⟩, step257667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169920 : Forces 13 101 12 [1,2,0,0,7,0,5,9,8,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step104390 : Forces 13 101 11 [1,2,0,0,7,0,5,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step169916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169917⟩, step169918⟩, True.intro⟩, step169919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53386 : Forces 13 101 10 [1,2,0,0,7,0,5,9,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104390
  decide +kernel

theorem step169921 : Forces 13 101 12 [1,2,0,0,7,0,5,0,8,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step169922 : Forces 13 101 12 [1,2,11,0,7,0,5,0,8,9,6,4] [] Required := by
  refine priced 10001 [(435,p 0x2a4a0e3c731458a41852082902),(435,p 0x26420e3c731458841842082102),(2173,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step257669 : Forces 13 101 13 [1,2,0,11,7,0,5,0,8,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257670 : Forces 13 101 13 [1,2,12,11,7,0,5,0,8,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step257671 : Forces 13 101 13 [1,2,0,11,7,12,5,0,8,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step257672 : Forces 13 101 13 [1,2,0,11,7,0,5,12,8,9,6,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step169923 : Forces 13 101 12 [1,2,0,11,7,0,5,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step257669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257670⟩, True.intro⟩, True.intro⟩, step257671⟩, True.intro⟩, step257672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169924 : Forces 13 101 12 [1,2,0,0,7,11,5,0,8,9,6,4] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step169925 : Forces 13 101 12 [1,2,0,0,7,0,5,11,8,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step104391 : Forces 13 101 11 [1,2,0,0,7,0,5,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step169921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169922⟩, step169923⟩, True.intro⟩, step169924⟩, True.intro⟩, step169925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53387 : Forces 13 101 10 [1,2,0,0,7,0,5,0,8,9,6,4] [] Required := by
  refine advance 10 12 ?_ step104391
  decide +kernel

theorem step23878 : Forces 13 101 9 [1,2,0,0,7,0,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step53382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53383⟩, step53384⟩, True.intro⟩, step53385⟩, True.intro⟩, step53386⟩, True.intro⟩, step53387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53388 : Forces 13 101 10 [1,2,0,0,7,0,5,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step53389 : Forces 13 101 10 [1,2,9,0,7,0,5,0,0,8,6,4] [] Required := by
  refine priced 10001 [(625,p 0xca64a0e44731478a41852082902),(938,p 0xaa2420e3c63142108),(2187,p 0x2a89083863182108),(625,p 0x1084063182108)] ?_
  decide +kernel

theorem step169926 : Forces 13 101 12 [1,2,0,9,7,0,5,0,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step169927 : Forces 13 101 12 [1,2,11,9,7,0,5,0,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step169928 : Forces 13 101 12 [1,2,0,9,7,11,5,0,0,8,6,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step169929 : Forces 13 101 12 [1,2,0,9,7,0,5,11,0,8,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step257673 : Forces 13 101 13 [1,2,0,9,7,0,5,0,11,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257674 : Forces 13 101 13 [1,2,12,9,7,0,5,0,11,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step257675 : Forces 13 101 13 [1,2,0,9,7,12,5,0,11,8,6,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step257676 : Forces 13 101 13 [1,2,0,9,7,0,5,12,11,8,6,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step169930 : Forces 13 101 12 [1,2,0,9,7,0,5,0,11,8,6,4] [] Required := by
  refine splitGap ?_ step257673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257674⟩, True.intro⟩, True.intro⟩, step257675⟩, True.intro⟩, step257676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104392 : Forces 13 101 11 [1,2,0,9,7,0,5,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step169926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169927⟩, True.intro⟩, True.intro⟩, step169928⟩, True.intro⟩, step169929⟩, step169930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53390 : Forces 13 101 10 [1,2,0,9,7,0,5,0,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step104392
  decide +kernel

theorem step53391 : Forces 13 101 10 [1,2,0,0,7,9,5,0,0,8,6,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step53392 : Forces 13 101 10 [1,2,0,0,7,0,5,9,0,8,6,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step169931 : Forces 13 101 12 [1,2,0,0,7,0,5,0,9,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step169932 : Forces 13 101 12 [1,2,11,0,7,0,5,0,9,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step169933 : Forces 13 101 12 [1,2,0,11,7,0,5,0,9,8,6,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step169934 : Forces 13 101 12 [1,2,0,0,7,11,5,0,9,8,6,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step169935 : Forces 13 101 12 [1,2,0,0,7,0,5,11,9,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step104393 : Forces 13 101 11 [1,2,0,0,7,0,5,0,9,8,6,4] [] Required := by
  refine splitGap ?_ step169931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169932⟩, step169933⟩, True.intro⟩, step169934⟩, True.intro⟩, step169935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53393 : Forces 13 101 10 [1,2,0,0,7,0,5,0,9,8,6,4] [] Required := by
  refine advance 10 12 ?_ step104393
  decide +kernel

theorem step23879 : Forces 13 101 9 [1,2,0,0,7,0,5,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step53388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53389⟩, step53390⟩, True.intro⟩, step53391⟩, True.intro⟩, step53392⟩, step53393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10880 : Forces 13 101 8 [1,2,0,0,7,0,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step23873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23874⟩, step23875⟩, True.intro⟩, step23876⟩, True.intro⟩, step23877⟩, step23878⟩, step23879⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
