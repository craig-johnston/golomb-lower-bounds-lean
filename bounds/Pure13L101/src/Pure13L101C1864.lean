import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step93872 : Forces 13 101 10 [3,1,0,0,6,0,8,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step93873 : Forces 13 101 10 [3,1,9,0,6,0,8,0,0,0,2,5] [] Required := by
  refine priced 9998 [(833,p 0x32ca64a0e44731468a41852082902),(2500,p 0x2e99084063182108),(2500,p 0x4c8420318c)] ?_
  decide +kernel

theorem step93874 : Forces 13 101 10 [3,1,0,9,6,0,8,0,0,0,2,5] [] Required := by
  refine priced 9999 [(370,p 0x32cb24a0e4c831439882c518828c2),(741,p 0x32cae4a0e44831439882c518828c2),(370,p 0x174c8420318c)] ?_
  decide +kernel

theorem step157659 : Forces 13 101 11 [3,1,0,0,6,9,8,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step157660 : Forces 13 101 11 [3,1,10,0,6,9,8,0,0,0,2,5] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step240430 : Forces 13 101 12 [3,1,0,10,6,9,8,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step240431 : Forces 13 101 12 [3,1,11,10,6,9,8,0,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step335893 : Forces 13 101 13 [3,1,0,10,6,9,8,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step335894 : Forces 13 101 13 [3,1,12,10,6,9,8,11,0,0,2,5] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step335895 : Forces 13 101 13 [3,1,0,10,6,9,8,11,12,0,2,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step335896 : Forces 13 101 13 [3,1,0,10,6,9,8,11,0,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240432 : Forces 13 101 12 [3,1,0,10,6,9,8,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step335893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335895⟩, step335896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335897 : Forces 13 101 13 [3,1,0,10,6,9,8,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335898 : Forces 13 101 13 [3,1,12,10,6,9,8,0,11,0,2,5] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step335899 : Forces 13 101 13 [3,1,0,10,6,9,8,12,11,0,2,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step335900 : Forces 13 101 13 [3,1,0,10,6,9,8,0,11,12,2,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step240433 : Forces 13 101 12 [3,1,0,10,6,9,8,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step335897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335899⟩, True.intro⟩, step335900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335901 : Forces 13 101 13 [3,1,0,10,6,9,8,0,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step335902 : Forces 13 101 13 [3,1,12,10,6,9,8,0,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step335903 : Forces 13 101 13 [3,1,0,10,6,9,8,12,0,11,2,5] [] Required := by
  refine priced 2 [(1,p 0x25290e18c4),(1,p 0x4a52)] ?_
  decide +kernel

theorem step335904 : Forces 13 101 13 [3,1,0,10,6,9,8,0,12,11,2,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step240434 : Forces 13 101 12 [3,1,0,10,6,9,8,0,0,11,2,5] [] Required := by
  refine splitGap ?_ step335901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335903⟩, step335904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157661 : Forces 13 101 11 [3,1,0,10,6,9,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step240430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240432⟩, step240433⟩, step240434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240435 : Forces 13 101 12 [3,1,0,0,6,9,8,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step240436 : Forces 13 101 12 [3,1,11,0,6,9,8,10,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step240437 : Forces 13 101 12 [3,1,0,11,6,9,8,10,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step335905 : Forces 13 101 13 [3,1,0,0,6,9,8,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335906 : Forces 13 101 13 [3,1,12,0,6,9,8,10,11,0,2,5] [] Required := by
  refine priced 2 [(1,p 0xb5282908)] ?_
  decide +kernel

theorem step335907 : Forces 13 101 13 [3,1,0,12,6,9,8,10,11,0,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step335908 : Forces 13 101 13 [3,1,0,0,6,9,8,10,11,12,2,5] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step240438 : Forces 13 101 12 [3,1,0,0,6,9,8,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step335905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335906⟩, step335907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240439 : Forces 13 101 12 [3,1,0,0,6,9,8,10,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step157662 : Forces 13 101 11 [3,1,0,0,6,9,8,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step240435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240436⟩, step240437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240438⟩, step240439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240440 : Forces 13 101 12 [3,1,0,0,6,9,8,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step240441 : Forces 13 101 12 [3,1,11,0,6,9,8,0,10,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step240442 : Forces 13 101 12 [3,1,0,11,6,9,8,0,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step335909 : Forces 13 101 13 [3,1,0,0,6,9,8,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step429607 : Forces 13 101 15 [3,1,12,0,6,9,8,11,10,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429608 : Forces 13 101 15 [3,1,12,14,6,9,8,11,10,0,2,5] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step429609 : Forces 13 101 15 [3,1,12,0,6,9,8,11,10,14,2,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step397224 : Forces 13 101 14 [3,1,12,0,6,9,8,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step429607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335910 : Forces 13 101 13 [3,1,12,0,6,9,8,11,10,0,2,5] [] Required := by
  refine advance 1 3 ?_ step397224
  decide +kernel

theorem step335911 : Forces 13 101 13 [3,1,0,12,6,9,8,11,10,0,2,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step335912 : Forces 13 101 13 [3,1,0,0,6,9,8,11,10,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240443 : Forces 13 101 12 [3,1,0,0,6,9,8,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step335909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335910⟩, step335911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240444 : Forces 13 101 12 [3,1,0,0,6,9,8,0,10,11,2,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step157663 : Forces 13 101 11 [3,1,0,0,6,9,8,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step240440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240441⟩, step240442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240443⟩, True.intro⟩, step240444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157664 : Forces 13 101 11 [3,1,0,0,6,9,8,0,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step93875 : Forces 13 101 10 [3,1,0,0,6,9,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step157659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157660⟩, step157661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157662⟩, step157663⟩, step157664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157665 : Forces 13 101 11 [3,1,0,0,6,0,8,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step157666 : Forces 13 101 11 [3,1,10,0,6,0,8,9,0,0,2,5] [] Required := by
  refine priced 10000 [(769,p 0x1964b4a04a4e44831468a41852082902),(769,p 0xca64a503c63142908),(770,p 0xba64a503c63142908),(769,p 0x4a52)] ?_
  decide +kernel

theorem step240445 : Forces 13 101 12 [3,1,0,10,6,0,8,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step240446 : Forces 13 101 12 [3,1,11,10,6,0,8,9,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step240447 : Forces 13 101 12 [3,1,0,10,6,11,8,9,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step240448 : Forces 13 101 12 [3,1,0,10,6,0,8,9,11,0,2,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step335913 : Forces 13 101 13 [3,1,0,10,6,0,8,9,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step335914 : Forces 13 101 13 [3,1,12,10,6,0,8,9,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step335915 : Forces 13 101 13 [3,1,0,10,6,12,8,9,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step335916 : Forces 13 101 13 [3,1,0,10,6,0,8,9,12,11,2,5] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step240449 : Forces 13 101 12 [3,1,0,10,6,0,8,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step335913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335914⟩, True.intro⟩, True.intro⟩, step335915⟩, True.intro⟩, True.intro⟩, step335916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157667 : Forces 13 101 11 [3,1,0,10,6,0,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step240445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240446⟩, True.intro⟩, True.intro⟩, step240447⟩, True.intro⟩, True.intro⟩, step240448⟩, step240449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240450 : Forces 13 101 12 [3,1,0,0,6,10,8,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step240451 : Forces 13 101 12 [3,1,11,0,6,10,8,9,0,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x174c94a02908)] ?_
  decide +kernel

theorem step240452 : Forces 13 101 12 [3,1,0,11,6,10,8,9,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step335917 : Forces 13 101 13 [3,1,0,0,6,10,8,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335918 : Forces 13 101 13 [3,1,12,0,6,10,8,9,11,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step335919 : Forces 13 101 13 [3,1,0,12,6,10,8,9,11,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step335920 : Forces 13 101 13 [3,1,0,0,6,10,8,9,11,12,2,5] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step240453 : Forces 13 101 12 [3,1,0,0,6,10,8,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step335917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335918⟩, step335919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240454 : Forces 13 101 12 [3,1,0,0,6,10,8,9,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step157668 : Forces 13 101 11 [3,1,0,0,6,10,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step240450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240451⟩, step240452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240453⟩, step240454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240455 : Forces 13 101 12 [3,1,0,0,6,0,8,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step397225 : Forces 13 101 14 [3,1,11,0,6,0,8,9,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step397226 : Forces 13 101 14 [3,1,11,13,6,0,8,9,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step397227 : Forces 13 101 14 [3,1,11,0,6,13,8,9,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step397228 : Forces 13 101 14 [3,1,11,0,6,0,8,9,10,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step335921 : Forces 13 101 13 [3,1,11,0,6,0,8,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step397225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397226⟩, True.intro⟩, step397227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240456 : Forces 13 101 12 [3,1,11,0,6,0,8,9,10,0,2,5] [] Required := by
  refine advance 1 3 ?_ step335921
  decide +kernel

theorem step240457 : Forces 13 101 12 [3,1,0,11,6,0,8,9,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step240458 : Forces 13 101 12 [3,1,0,0,6,11,8,9,10,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step240459 : Forces 13 101 12 [3,1,0,0,6,0,8,9,10,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step157669 : Forces 13 101 11 [3,1,0,0,6,0,8,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step240455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240456⟩, step240457⟩, True.intro⟩, step240458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157670 : Forces 13 101 11 [3,1,0,0,6,0,8,9,0,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step93876 : Forces 13 101 10 [3,1,0,0,6,0,8,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step157665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157666⟩, step157667⟩, True.intro⟩, step157668⟩, True.intro⟩, True.intro⟩, step157669⟩, step157670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157671 : Forces 13 101 11 [3,1,0,0,6,0,8,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step335922 : Forces 13 101 13 [3,1,10,0,6,0,8,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step335923 : Forces 13 101 13 [3,1,10,12,6,0,8,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step397229 : Forces 13 101 14 [3,1,10,0,6,12,8,0,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step397230 : Forces 13 101 14 [3,1,10,13,6,12,8,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step443429 : Forces 13 101 16 [3,1,10,0,6,12,8,13,9,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443430 : Forces 13 101 16 [3,1,10,15,6,12,8,13,9,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step443431 : Forces 13 101 16 [3,1,10,0,6,12,8,13,9,15,2,5] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step429610 : Forces 13 101 15 [3,1,10,0,6,12,8,13,9,0,2,5] [] Required := by
  refine splitGap ?_ step443429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397231 : Forces 13 101 14 [3,1,10,0,6,12,8,13,9,0,2,5] [] Required := by
  refine advance 0 3 ?_ step429610
  decide +kernel

theorem step397232 : Forces 13 101 14 [3,1,10,0,6,12,8,0,9,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step335924 : Forces 13 101 13 [3,1,10,0,6,12,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step397229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397231⟩, True.intro⟩, step397232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397233 : Forces 13 101 14 [3,1,10,0,6,0,8,12,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step397234 : Forces 13 101 14 [3,1,10,13,6,0,8,12,9,0,2,5] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step397235 : Forces 13 101 14 [3,1,10,0,6,13,8,12,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step397236 : Forces 13 101 14 [3,1,10,0,6,0,8,12,9,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step335925 : Forces 13 101 13 [3,1,10,0,6,0,8,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step397233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397234⟩, True.intro⟩, step397235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335926 : Forces 13 101 13 [3,1,10,0,6,0,8,0,9,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step240460 : Forces 13 101 12 [3,1,10,0,6,0,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step335922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step335923⟩, True.intro⟩, step335924⟩, True.intro⟩, step335925⟩, True.intro⟩, step335926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157672 : Forces 13 101 11 [3,1,10,0,6,0,8,0,9,0,2,5] [] Required := by
  refine advance 1 3 ?_ step240460
  decide +kernel

theorem step240461 : Forces 13 101 12 [3,1,0,10,6,0,8,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step240462 : Forces 13 101 12 [3,1,11,10,6,0,8,0,9,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step335927 : Forces 13 101 13 [3,1,0,10,6,11,8,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335928 : Forces 13 101 13 [3,1,12,10,6,11,8,0,9,0,2,5] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step335929 : Forces 13 101 13 [3,1,0,10,6,11,8,12,9,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step335930 : Forces 13 101 13 [3,1,0,10,6,11,8,0,9,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step240463 : Forces 13 101 12 [3,1,0,10,6,11,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step335927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335929⟩, True.intro⟩, step335930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240464 : Forces 13 101 12 [3,1,0,10,6,0,8,11,9,0,2,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step335931 : Forces 13 101 13 [3,1,0,10,6,0,8,0,9,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step335932 : Forces 13 101 13 [3,1,12,10,6,0,8,0,9,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step335933 : Forces 13 101 13 [3,1,0,10,6,12,8,0,9,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step335934 : Forces 13 101 13 [3,1,0,10,6,0,8,12,9,11,2,5] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step240465 : Forces 13 101 12 [3,1,0,10,6,0,8,0,9,11,2,5] [] Required := by
  refine splitGap ?_ step335931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335932⟩, True.intro⟩, True.intro⟩, step335933⟩, True.intro⟩, step335934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157673 : Forces 13 101 11 [3,1,0,10,6,0,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step240461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240462⟩, True.intro⟩, True.intro⟩, step240463⟩, True.intro⟩, step240464⟩, True.intro⟩, step240465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240466 : Forces 13 101 12 [3,1,0,0,6,10,8,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step397237 : Forces 13 101 14 [3,1,11,0,6,10,8,0,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step397238 : Forces 13 101 14 [3,1,11,13,6,10,8,0,9,0,2,5] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step429611 : Forces 13 101 15 [3,1,11,0,6,10,8,13,9,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429612 : Forces 13 101 15 [3,1,11,14,6,10,8,13,9,0,2,5] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step429613 : Forces 13 101 15 [3,1,11,0,6,10,8,13,9,14,2,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step397239 : Forces 13 101 14 [3,1,11,0,6,10,8,13,9,0,2,5] [] Required := by
  refine splitGap ?_ step429611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397240 : Forces 13 101 14 [3,1,11,0,6,10,8,0,9,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step335935 : Forces 13 101 13 [3,1,11,0,6,10,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step397237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397239⟩, True.intro⟩, step397240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240467 : Forces 13 101 12 [3,1,11,0,6,10,8,0,9,0,2,5] [] Required := by
  refine advance 1 3 ?_ step335935
  decide +kernel

theorem step335936 : Forces 13 101 13 [3,1,0,11,6,10,8,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335937 : Forces 13 101 13 [3,1,12,11,6,10,8,0,9,0,2,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step397241 : Forces 13 101 14 [3,1,0,11,6,10,8,12,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397242 : Forces 13 101 14 [3,1,13,11,6,10,8,12,9,0,2,5] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step397243 : Forces 13 101 14 [3,1,0,11,6,10,8,12,9,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step335938 : Forces 13 101 13 [3,1,0,11,6,10,8,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step397241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397244 : Forces 13 101 14 [3,1,0,11,6,10,8,0,9,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step397245 : Forces 13 101 14 [3,1,13,11,6,10,8,0,9,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step397246 : Forces 13 101 14 [3,1,0,11,6,10,8,13,9,12,2,5] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step335939 : Forces 13 101 13 [3,1,0,11,6,10,8,0,9,12,2,5] [] Required := by
  refine splitGap ?_ step397244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240468 : Forces 13 101 12 [3,1,0,11,6,10,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step335936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335938⟩, True.intro⟩, step335939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335940 : Forces 13 101 13 [3,1,0,0,6,10,8,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335941 : Forces 13 101 13 [3,1,12,0,6,10,8,11,9,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step335942 : Forces 13 101 13 [3,1,0,12,6,10,8,11,9,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step335943 : Forces 13 101 13 [3,1,0,0,6,10,8,11,9,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240469 : Forces 13 101 12 [3,1,0,0,6,10,8,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step335940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335941⟩, step335942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240470 : Forces 13 101 12 [3,1,0,0,6,10,8,0,9,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step157674 : Forces 13 101 11 [3,1,0,0,6,10,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step240466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240467⟩, step240468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240469⟩, True.intro⟩, step240470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240471 : Forces 13 101 12 [3,1,0,0,6,0,8,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step397247 : Forces 13 101 14 [3,1,11,0,6,0,8,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step397248 : Forces 13 101 14 [3,1,11,13,6,0,8,10,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step397249 : Forces 13 101 14 [3,1,11,0,6,13,8,10,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step397250 : Forces 13 101 14 [3,1,11,0,6,0,8,10,9,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step335944 : Forces 13 101 13 [3,1,11,0,6,0,8,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step397247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397248⟩, True.intro⟩, step397249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240472 : Forces 13 101 12 [3,1,11,0,6,0,8,10,9,0,2,5] [] Required := by
  refine advance 1 3 ?_ step335944
  decide +kernel

theorem step240473 : Forces 13 101 12 [3,1,0,11,6,0,8,10,9,0,2,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step240474 : Forces 13 101 12 [3,1,0,0,6,11,8,10,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step240475 : Forces 13 101 12 [3,1,0,0,6,0,8,10,9,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step157675 : Forces 13 101 11 [3,1,0,0,6,0,8,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step240471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240472⟩, step240473⟩, True.intro⟩, step240474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157676 : Forces 13 101 11 [3,1,0,0,6,0,8,0,9,10,2,5] [] Required := by
  refine priced 33 [(1,p 0x64b41c990628f2c518828c2),(3,p 0x4c941c78e628b24418818c2),(3,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step93877 : Forces 13 101 10 [3,1,0,0,6,0,8,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step157671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157672⟩, step157673⟩, True.intro⟩, step157674⟩, True.intro⟩, step157675⟩, True.intro⟩, step157676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157677 : Forces 13 101 11 [3,1,0,0,6,0,8,0,0,9,2,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step157678 : Forces 13 101 11 [3,1,10,0,6,0,8,0,0,9,2,5] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step157679 : Forces 13 101 11 [3,1,0,10,6,0,8,0,0,9,2,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step157680 : Forces 13 101 11 [3,1,0,0,6,10,8,0,0,9,2,5] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step335945 : Forces 13 101 13 [3,1,0,0,6,0,8,10,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step335946 : Forces 13 101 13 [3,1,12,0,6,0,8,10,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step335947 : Forces 13 101 13 [3,1,0,12,6,0,8,10,0,9,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step335948 : Forces 13 101 13 [3,1,0,0,6,12,8,10,0,9,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step335949 : Forces 13 101 13 [3,1,0,0,6,0,8,10,12,9,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step240476 : Forces 13 101 12 [3,1,0,0,6,0,8,10,0,9,2,5] [] Required := by
  refine splitGap ?_ step335945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335946⟩, step335947⟩, True.intro⟩, step335948⟩, True.intro⟩, True.intro⟩, step335949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157681 : Forces 13 101 11 [3,1,0,0,6,0,8,10,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step240476
  decide +kernel

theorem step157682 : Forces 13 101 11 [3,1,0,0,6,0,8,0,10,9,2,5] [] Required := by
  refine priced 33 [(1,p 0x64b41c990628f2c518828c2),(3,p 0x4c941c78e628b24418818c2),(3,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step93878 : Forces 13 101 10 [3,1,0,0,6,0,8,0,0,9,2,5] [] Required := by
  refine splitGap ?_ step157677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157678⟩, step157679⟩, True.intro⟩, step157680⟩, True.intro⟩, step157681⟩, step157682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45777 : Forces 13 101 9 [3,1,0,0,6,0,8,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step93872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93873⟩, step93874⟩, True.intro⟩, step93875⟩, True.intro⟩, step93876⟩, step93877⟩, step93878⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
