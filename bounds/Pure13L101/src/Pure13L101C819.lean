import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step124415 : Forces 13 101 11 [1,3,0,0,5,8,6,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step124416 : Forces 13 101 11 [1,3,10,0,5,8,6,0,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step198216 : Forces 13 101 12 [1,3,0,10,5,8,6,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step198217 : Forces 13 101 12 [1,3,11,10,5,8,6,0,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step287996 : Forces 13 101 13 [1,3,0,10,5,8,6,11,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step287997 : Forces 13 101 13 [1,3,12,10,5,8,6,11,0,0,7,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step287998 : Forces 13 101 13 [1,3,0,10,5,8,6,11,12,0,7,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step287999 : Forces 13 101 13 [1,3,0,10,5,8,6,11,0,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step198218 : Forces 13 101 12 [1,3,0,10,5,8,6,11,0,0,7,2] [] Required := by
  refine splitGap ?_ step287996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287998⟩, step287999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288000 : Forces 13 101 13 [1,3,0,10,5,8,6,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step288001 : Forces 13 101 13 [1,3,12,10,5,8,6,0,11,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step288002 : Forces 13 101 13 [1,3,0,10,5,8,6,12,11,0,7,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step288003 : Forces 13 101 13 [1,3,0,10,5,8,6,0,11,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step198219 : Forces 13 101 12 [1,3,0,10,5,8,6,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step288000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288002⟩, True.intro⟩, step288003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288004 : Forces 13 101 13 [1,3,0,10,5,8,6,0,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step288005 : Forces 13 101 13 [1,3,12,10,5,8,6,0,0,11,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step288006 : Forces 13 101 13 [1,3,0,10,5,8,6,12,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step288007 : Forces 13 101 13 [1,3,0,10,5,8,6,0,12,11,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step198220 : Forces 13 101 12 [1,3,0,10,5,8,6,0,0,11,7,2] [] Required := by
  refine splitGap ?_ step288004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288006⟩, step288007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124417 : Forces 13 101 11 [1,3,0,10,5,8,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step198216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198218⟩, step198219⟩, step198220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198221 : Forces 13 101 12 [1,3,0,0,5,8,6,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step198222 : Forces 13 101 12 [1,3,11,0,5,8,6,10,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step198223 : Forces 13 101 12 [1,3,0,11,5,8,6,10,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step288008 : Forces 13 101 13 [1,3,0,0,5,8,6,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288009 : Forces 13 101 13 [1,3,12,0,5,8,6,10,11,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step436220 : Forces 13 101 16 [1,3,0,12,5,8,6,10,11,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436221 : Forces 13 101 16 [1,3,15,12,5,8,6,10,11,0,7,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step436222 : Forces 13 101 16 [1,3,0,12,5,8,6,10,11,15,7,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step413667 : Forces 13 101 15 [1,3,0,12,5,8,6,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step436220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367980 : Forces 13 101 14 [1,3,0,12,5,8,6,10,11,0,7,2] [] Required := by
  refine advance 5 7 ?_ step413667
  decide +kernel

theorem step288010 : Forces 13 101 13 [1,3,0,12,5,8,6,10,11,0,7,2] [] Required := by
  refine advance 4 6 ?_ step367980
  decide +kernel

theorem step288011 : Forces 13 101 13 [1,3,0,0,5,8,6,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step198224 : Forces 13 101 12 [1,3,0,0,5,8,6,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step288008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288009⟩, step288010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198225 : Forces 13 101 12 [1,3,0,0,5,8,6,10,0,11,7,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step124418 : Forces 13 101 11 [1,3,0,0,5,8,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step198221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198222⟩, step198223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198224⟩, step198225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198226 : Forces 13 101 12 [1,3,0,0,5,8,6,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step198227 : Forces 13 101 12 [1,3,11,0,5,8,6,0,10,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step288012 : Forces 13 101 13 [1,3,0,11,5,8,6,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step288013 : Forces 13 101 13 [1,3,12,11,5,8,6,0,10,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step436223 : Forces 13 101 16 [1,3,0,11,5,8,6,12,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436224 : Forces 13 101 16 [1,3,15,11,5,8,6,12,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step436225 : Forces 13 101 16 [1,3,0,11,5,8,6,12,10,15,7,2] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step413668 : Forces 13 101 15 [1,3,0,11,5,8,6,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step436223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367981 : Forces 13 101 14 [1,3,0,11,5,8,6,12,10,0,7,2] [] Required := by
  refine advance 5 7 ?_ step413668
  decide +kernel

theorem step288014 : Forces 13 101 13 [1,3,0,11,5,8,6,12,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step367981
  decide +kernel

theorem step288015 : Forces 13 101 13 [1,3,0,11,5,8,6,0,10,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step198228 : Forces 13 101 12 [1,3,0,11,5,8,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step288012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288014⟩, True.intro⟩, step288015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288016 : Forces 13 101 13 [1,3,0,0,5,8,6,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288017 : Forces 13 101 13 [1,3,12,0,5,8,6,11,10,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xc5282908),(1,p 0xa5282908)] ?_
  decide +kernel

theorem step288018 : Forces 13 101 13 [1,3,0,12,5,8,6,11,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step288019 : Forces 13 101 13 [1,3,0,0,5,8,6,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step198229 : Forces 13 101 12 [1,3,0,0,5,8,6,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step288016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288017⟩, step288018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288020 : Forces 13 101 13 [1,3,0,0,5,8,6,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step288021 : Forces 13 101 13 [1,3,12,0,5,8,6,0,10,11,7,2] [] Required := by
  refine priced 2 [(1,p 0x44841c2108),(1,p 0x2108)] ?_
  decide +kernel

theorem step436226 : Forces 13 101 16 [1,3,0,12,5,8,6,0,10,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step436227 : Forces 13 101 16 [1,3,15,12,5,8,6,0,10,11,7,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step436228 : Forces 13 101 16 [1,3,0,12,5,8,6,15,10,11,7,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step413669 : Forces 13 101 15 [1,3,0,12,5,8,6,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step436226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367982 : Forces 13 101 14 [1,3,0,12,5,8,6,0,10,11,7,2] [] Required := by
  refine advance 5 7 ?_ step413669
  decide +kernel

theorem step288022 : Forces 13 101 13 [1,3,0,12,5,8,6,0,10,11,7,2] [] Required := by
  refine advance 4 6 ?_ step367982
  decide +kernel

theorem step288023 : Forces 13 101 13 [1,3,0,0,5,8,6,12,10,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step198230 : Forces 13 101 12 [1,3,0,0,5,8,6,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step288020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288021⟩, step288022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124419 : Forces 13 101 11 [1,3,0,0,5,8,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step198226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198227⟩, step198228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198229⟩, True.intro⟩, step198230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124420 : Forces 13 101 11 [1,3,0,0,5,8,6,0,0,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step68113 : Forces 13 101 10 [1,3,0,0,5,8,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step124415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124416⟩, step124417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124418⟩, step124419⟩, step124420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32026 : Forces 13 101 9 [1,3,0,0,5,8,6,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68113
  decide +kernel

theorem step124421 : Forces 13 101 11 [1,3,0,0,5,0,6,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step124422 : Forces 13 101 11 [1,3,10,0,5,0,6,8,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step198231 : Forces 13 101 12 [1,3,0,10,5,0,6,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step198232 : Forces 13 101 12 [1,3,11,10,5,0,6,8,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step288024 : Forces 13 101 13 [1,3,0,10,5,11,6,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step288025 : Forces 13 101 13 [1,3,12,10,5,11,6,8,0,0,7,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step288026 : Forces 13 101 13 [1,3,0,10,5,11,6,8,12,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step367983 : Forces 13 101 14 [1,3,0,10,5,11,6,8,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step367984 : Forces 13 101 14 [1,3,13,10,5,11,6,8,0,12,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step367985 : Forces 13 101 14 [1,3,0,10,5,11,6,8,13,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step288027 : Forces 13 101 13 [1,3,0,10,5,11,6,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step367983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198233 : Forces 13 101 12 [1,3,0,10,5,11,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step288024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288026⟩, step288027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288028 : Forces 13 101 13 [1,3,0,10,5,0,6,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288029 : Forces 13 101 13 [1,3,12,10,5,0,6,8,11,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step367986 : Forces 13 101 14 [1,3,0,10,5,12,6,8,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367987 : Forces 13 101 14 [1,3,13,10,5,12,6,8,11,0,7,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step367988 : Forces 13 101 14 [1,3,0,10,5,12,6,8,11,13,7,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step288030 : Forces 13 101 13 [1,3,0,10,5,12,6,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step367986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288031 : Forces 13 101 13 [1,3,0,10,5,0,6,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step198234 : Forces 13 101 12 [1,3,0,10,5,0,6,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step288028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288029⟩, True.intro⟩, True.intro⟩, step288030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288032 : Forces 13 101 13 [1,3,0,10,5,0,6,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step288033 : Forces 13 101 13 [1,3,12,10,5,0,6,8,0,11,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step288034 : Forces 13 101 13 [1,3,0,10,5,12,6,8,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step288035 : Forces 13 101 13 [1,3,0,10,5,0,6,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step198235 : Forces 13 101 12 [1,3,0,10,5,0,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step288032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288033⟩, True.intro⟩, True.intro⟩, step288034⟩, True.intro⟩, True.intro⟩, step288035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124423 : Forces 13 101 11 [1,3,0,10,5,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step198231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198232⟩, True.intro⟩, True.intro⟩, step198233⟩, True.intro⟩, True.intro⟩, step198234⟩, step198235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198236 : Forces 13 101 12 [1,3,0,0,5,10,6,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step198237 : Forces 13 101 12 [1,3,11,0,5,10,6,8,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step198238 : Forces 13 101 12 [1,3,0,11,5,10,6,8,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step288036 : Forces 13 101 13 [1,3,0,0,5,10,6,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288037 : Forces 13 101 13 [1,3,12,0,5,10,6,8,11,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step367989 : Forces 13 101 14 [1,3,0,12,5,10,6,8,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367990 : Forces 13 101 14 [1,3,13,12,5,10,6,8,11,0,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step367991 : Forces 13 101 14 [1,3,0,12,5,10,6,8,11,13,7,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step288038 : Forces 13 101 13 [1,3,0,12,5,10,6,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step367989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288039 : Forces 13 101 13 [1,3,0,0,5,10,6,8,11,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step198239 : Forces 13 101 12 [1,3,0,0,5,10,6,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step288036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288037⟩, step288038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288040 : Forces 13 101 13 [1,3,0,0,5,10,6,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step288041 : Forces 13 101 13 [1,3,12,0,5,10,6,8,0,11,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step367992 : Forces 13 101 14 [1,3,0,12,5,10,6,8,0,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step367993 : Forces 13 101 14 [1,3,13,12,5,10,6,8,0,11,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step367994 : Forces 13 101 14 [1,3,0,12,5,10,6,8,13,11,7,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step288042 : Forces 13 101 13 [1,3,0,12,5,10,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step367992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288043 : Forces 13 101 13 [1,3,0,0,5,10,6,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step198240 : Forces 13 101 12 [1,3,0,0,5,10,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step288040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288041⟩, step288042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124424 : Forces 13 101 11 [1,3,0,0,5,10,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step198236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198237⟩, step198238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198239⟩, step198240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198241 : Forces 13 101 12 [1,3,0,0,5,0,6,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step198242 : Forces 13 101 12 [1,3,11,0,5,0,6,8,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step288044 : Forces 13 101 13 [1,3,0,11,5,0,6,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288045 : Forces 13 101 13 [1,3,12,11,5,0,6,8,10,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step288046 : Forces 13 101 13 [1,3,0,11,5,12,6,8,10,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step367995 : Forces 13 101 14 [1,3,0,11,5,0,6,8,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step367996 : Forces 13 101 14 [1,3,13,11,5,0,6,8,10,12,7,2] [] Required := by
  refine collision 2 5 8 11 29 ?_
  decide +kernel

theorem step367997 : Forces 13 101 14 [1,3,0,11,5,13,6,8,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step288047 : Forces 13 101 13 [1,3,0,11,5,0,6,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step367995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367996⟩, True.intro⟩, True.intro⟩, step367997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198243 : Forces 13 101 12 [1,3,0,11,5,0,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step288044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288045⟩, True.intro⟩, True.intro⟩, step288046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288048 : Forces 13 101 13 [1,3,0,0,5,11,6,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288049 : Forces 13 101 13 [1,3,12,0,5,11,6,8,10,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step288050 : Forces 13 101 13 [1,3,0,12,5,11,6,8,10,0,7,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step288051 : Forces 13 101 13 [1,3,0,0,5,11,6,8,10,12,7,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step198244 : Forces 13 101 12 [1,3,0,0,5,11,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step288048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288049⟩, step288050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198245 : Forces 13 101 12 [1,3,0,0,5,0,6,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step124425 : Forces 13 101 11 [1,3,0,0,5,0,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step198241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198242⟩, step198243⟩, True.intro⟩, step198244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198246 : Forces 13 101 12 [1,3,0,0,5,0,6,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step198247 : Forces 13 101 12 [1,3,11,0,5,0,6,8,0,10,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step288052 : Forces 13 101 13 [1,3,0,11,5,0,6,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step288053 : Forces 13 101 13 [1,3,12,11,5,0,6,8,0,10,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step288054 : Forces 13 101 13 [1,3,0,11,5,12,6,8,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step367998 : Forces 13 101 14 [1,3,0,11,5,0,6,8,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step367999 : Forces 13 101 14 [1,3,13,11,5,0,6,8,12,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step368000 : Forces 13 101 14 [1,3,0,11,5,13,6,8,12,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step288055 : Forces 13 101 13 [1,3,0,11,5,0,6,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step367998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367999⟩, True.intro⟩, True.intro⟩, step368000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198248 : Forces 13 101 12 [1,3,0,11,5,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step288052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288053⟩, True.intro⟩, True.intro⟩, step288054⟩, True.intro⟩, True.intro⟩, step288055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198249 : Forces 13 101 12 [1,3,0,0,5,11,6,8,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step198250 : Forces 13 101 12 [1,3,0,0,5,0,6,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step124426 : Forces 13 101 11 [1,3,0,0,5,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step198246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198247⟩, step198248⟩, True.intro⟩, step198249⟩, True.intro⟩, True.intro⟩, step198250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68114 : Forces 13 101 10 [1,3,0,0,5,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step124421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124422⟩, step124423⟩, True.intro⟩, step124424⟩, True.intro⟩, True.intro⟩, step124425⟩, step124426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32027 : Forces 13 101 9 [1,3,0,0,5,0,6,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68114
  decide +kernel

theorem step124427 : Forces 13 101 11 [1,3,0,0,5,0,6,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step198251 : Forces 13 101 12 [1,3,10,0,5,0,6,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step198252 : Forces 13 101 12 [1,3,10,11,5,0,6,0,8,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step288056 : Forces 13 101 13 [1,3,10,0,5,11,6,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step288057 : Forces 13 101 13 [1,3,10,12,5,11,6,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step436229 : Forces 13 101 16 [1,3,10,0,5,11,6,12,8,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436230 : Forces 13 101 16 [1,3,10,15,5,11,6,12,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step436231 : Forces 13 101 16 [1,3,10,0,5,11,6,12,8,15,7,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step413670 : Forces 13 101 15 [1,3,10,0,5,11,6,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step436229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368001 : Forces 13 101 14 [1,3,10,0,5,11,6,12,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step413670
  decide +kernel

theorem step288058 : Forces 13 101 13 [1,3,10,0,5,11,6,12,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step368001
  decide +kernel

theorem step436232 : Forces 13 101 16 [1,3,10,0,5,11,6,0,8,12,7,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step436233 : Forces 13 101 16 [1,3,10,15,5,11,6,0,8,12,7,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step436234 : Forces 13 101 16 [1,3,10,0,5,11,6,15,8,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step413671 : Forces 13 101 15 [1,3,10,0,5,11,6,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step436232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368002 : Forces 13 101 14 [1,3,10,0,5,11,6,0,8,12,7,2] [] Required := by
  refine advance 0 3 ?_ step413671
  decide +kernel

theorem step288059 : Forces 13 101 13 [1,3,10,0,5,11,6,0,8,12,7,2] [] Required := by
  refine advance 1 3 ?_ step368002
  decide +kernel

theorem step198253 : Forces 13 101 12 [1,3,10,0,5,11,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step288056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288058⟩, True.intro⟩, step288059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288060 : Forces 13 101 13 [1,3,10,0,5,0,6,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step288061 : Forces 13 101 13 [1,3,10,12,5,0,6,11,8,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step288062 : Forces 13 101 13 [1,3,10,0,5,12,6,11,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step288063 : Forces 13 101 13 [1,3,10,0,5,0,6,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step198254 : Forces 13 101 12 [1,3,10,0,5,0,6,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step288060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288061⟩, True.intro⟩, step288062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288064 : Forces 13 101 13 [1,3,10,0,5,0,6,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step288065 : Forces 13 101 13 [1,3,10,12,5,0,6,0,8,11,7,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step288066 : Forces 13 101 13 [1,3,10,0,5,12,6,0,8,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step288067 : Forces 13 101 13 [1,3,10,0,5,0,6,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step198255 : Forces 13 101 12 [1,3,10,0,5,0,6,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step288064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288065⟩, True.intro⟩, step288066⟩, True.intro⟩, step288067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124428 : Forces 13 101 11 [1,3,10,0,5,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step198251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step198252⟩, True.intro⟩, step198253⟩, True.intro⟩, step198254⟩, True.intro⟩, step198255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198256 : Forces 13 101 12 [1,3,0,10,5,0,6,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198257 : Forces 13 101 12 [1,3,11,10,5,0,6,0,8,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step288068 : Forces 13 101 13 [1,3,0,10,5,11,6,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step288069 : Forces 13 101 13 [1,3,12,10,5,11,6,0,8,0,7,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step288070 : Forces 13 101 13 [1,3,0,10,5,11,6,12,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step368003 : Forces 13 101 14 [1,3,0,10,5,11,6,0,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step368004 : Forces 13 101 14 [1,3,13,10,5,11,6,0,8,12,7,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step368005 : Forces 13 101 14 [1,3,0,10,5,11,6,13,8,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step288071 : Forces 13 101 13 [1,3,0,10,5,11,6,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step368003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198258 : Forces 13 101 12 [1,3,0,10,5,11,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step288068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288070⟩, True.intro⟩, step288071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288072 : Forces 13 101 13 [1,3,0,10,5,0,6,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288073 : Forces 13 101 13 [1,3,12,10,5,0,6,11,8,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step288074 : Forces 13 101 13 [1,3,0,10,5,12,6,11,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step288075 : Forces 13 101 13 [1,3,0,10,5,0,6,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step198259 : Forces 13 101 12 [1,3,0,10,5,0,6,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step288072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288073⟩, True.intro⟩, True.intro⟩, step288074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288076 : Forces 13 101 13 [1,3,0,10,5,0,6,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step288077 : Forces 13 101 13 [1,3,12,10,5,0,6,0,8,11,7,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step288078 : Forces 13 101 13 [1,3,0,10,5,12,6,0,8,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step288079 : Forces 13 101 13 [1,3,0,10,5,0,6,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step198260 : Forces 13 101 12 [1,3,0,10,5,0,6,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step288076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288077⟩, True.intro⟩, True.intro⟩, step288078⟩, True.intro⟩, step288079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124429 : Forces 13 101 11 [1,3,0,10,5,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step198256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198257⟩, True.intro⟩, True.intro⟩, step198258⟩, True.intro⟩, step198259⟩, True.intro⟩, step198260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198261 : Forces 13 101 12 [1,3,0,0,5,10,6,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step198262 : Forces 13 101 12 [1,3,11,0,5,10,6,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step198263 : Forces 13 101 12 [1,3,0,11,5,10,6,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step288080 : Forces 13 101 13 [1,3,0,0,5,10,6,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288081 : Forces 13 101 13 [1,3,12,0,5,10,6,11,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step288082 : Forces 13 101 13 [1,3,0,12,5,10,6,11,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step288083 : Forces 13 101 13 [1,3,0,0,5,10,6,11,8,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step198264 : Forces 13 101 12 [1,3,0,0,5,10,6,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step288080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288081⟩, step288082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288084 : Forces 13 101 13 [1,3,0,0,5,10,6,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step288085 : Forces 13 101 13 [1,3,12,0,5,10,6,0,8,11,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step368006 : Forces 13 101 14 [1,3,0,12,5,10,6,0,8,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step368007 : Forces 13 101 14 [1,3,13,12,5,10,6,0,8,11,7,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step368008 : Forces 13 101 14 [1,3,0,12,5,10,6,13,8,11,7,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step288086 : Forces 13 101 13 [1,3,0,12,5,10,6,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step368006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288087 : Forces 13 101 13 [1,3,0,0,5,10,6,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step198265 : Forces 13 101 12 [1,3,0,0,5,10,6,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step288084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288085⟩, step288086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124430 : Forces 13 101 11 [1,3,0,0,5,10,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step198261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198262⟩, step198263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198264⟩, True.intro⟩, step198265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198266 : Forces 13 101 12 [1,3,0,0,5,0,6,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step288088 : Forces 13 101 13 [1,3,11,0,5,0,6,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step368009 : Forces 13 101 14 [1,3,11,12,5,0,6,10,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step368010 : Forces 13 101 14 [1,3,11,12,5,13,6,10,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step368011 : Forces 13 101 14 [1,3,11,12,5,0,6,10,8,13,7,2] [] Required := by
  refine collision 2 5 8 11 28 ?_
  decide +kernel

theorem step288089 : Forces 13 101 13 [1,3,11,12,5,0,6,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step368009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288090 : Forces 13 101 13 [1,3,11,0,5,12,6,10,8,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step368012 : Forces 13 101 14 [1,3,11,0,5,0,6,10,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step368013 : Forces 13 101 14 [1,3,11,13,5,0,6,10,8,12,7,2] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step368014 : Forces 13 101 14 [1,3,11,0,5,13,6,10,8,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step288091 : Forces 13 101 13 [1,3,11,0,5,0,6,10,8,12,7,2] [] Required := by
  refine splitGap ?_ step368012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368013⟩, True.intro⟩, step368014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198267 : Forces 13 101 12 [1,3,11,0,5,0,6,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step288088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288089⟩, True.intro⟩, step288090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198268 : Forces 13 101 12 [1,3,0,11,5,0,6,10,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step198269 : Forces 13 101 12 [1,3,0,0,5,11,6,10,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step198270 : Forces 13 101 12 [1,3,0,0,5,0,6,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step124431 : Forces 13 101 11 [1,3,0,0,5,0,6,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step198266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198267⟩, step198268⟩, True.intro⟩, step198269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198271 : Forces 13 101 12 [1,3,0,0,5,0,6,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step288092 : Forces 13 101 13 [1,3,11,0,5,0,6,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step288093 : Forces 13 101 13 [1,3,11,12,5,0,6,0,8,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step288094 : Forces 13 101 13 [1,3,11,0,5,12,6,0,8,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step288095 : Forces 13 101 13 [1,3,11,0,5,0,6,12,8,10,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step198272 : Forces 13 101 12 [1,3,11,0,5,0,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step288092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288093⟩, True.intro⟩, step288094⟩, True.intro⟩, step288095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288096 : Forces 13 101 13 [1,3,0,11,5,0,6,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step288097 : Forces 13 101 13 [1,3,12,11,5,0,6,0,8,10,7,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step288098 : Forces 13 101 13 [1,3,0,11,5,12,6,0,8,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step288099 : Forces 13 101 13 [1,3,0,11,5,0,6,12,8,10,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step198273 : Forces 13 101 12 [1,3,0,11,5,0,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step288096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288097⟩, True.intro⟩, True.intro⟩, step288098⟩, True.intro⟩, step288099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198274 : Forces 13 101 12 [1,3,0,0,5,11,6,0,8,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step198275 : Forces 13 101 12 [1,3,0,0,5,0,6,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step124432 : Forces 13 101 11 [1,3,0,0,5,0,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step198271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198272⟩, step198273⟩, True.intro⟩, step198274⟩, True.intro⟩, step198275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68115 : Forces 13 101 10 [1,3,0,0,5,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step124427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124428⟩, step124429⟩, True.intro⟩, step124430⟩, True.intro⟩, step124431⟩, True.intro⟩, step124432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32028 : Forces 13 101 9 [1,3,0,0,5,0,6,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68115
  decide +kernel

theorem step124433 : Forces 13 101 11 [1,3,0,0,5,0,6,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step198276 : Forces 13 101 12 [1,3,10,0,5,0,6,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step198277 : Forces 13 101 12 [1,3,10,11,5,0,6,0,0,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x653250722398a),(1,p 0x553250722398a)] ?_
  decide +kernel

theorem step198278 : Forces 13 101 12 [1,3,10,0,5,11,6,0,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step198279 : Forces 13 101 12 [1,3,10,0,5,0,6,11,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step288100 : Forces 13 101 13 [1,3,10,0,5,0,6,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step288101 : Forces 13 101 13 [1,3,10,12,5,0,6,0,11,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step288102 : Forces 13 101 13 [1,3,10,0,5,12,6,0,11,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step288103 : Forces 13 101 13 [1,3,10,0,5,0,6,12,11,8,7,2] [] Required := by
  refine priced 1 [(1,p 0x63182108)] ?_
  decide +kernel

theorem step198280 : Forces 13 101 12 [1,3,10,0,5,0,6,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step288100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288101⟩, True.intro⟩, step288102⟩, True.intro⟩, step288103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124434 : Forces 13 101 11 [1,3,10,0,5,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step198276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step198277⟩, True.intro⟩, step198278⟩, True.intro⟩, step198279⟩, step198280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124435 : Forces 13 101 11 [1,3,0,10,5,0,6,0,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step124436 : Forces 13 101 11 [1,3,0,0,5,10,6,0,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step198281 : Forces 13 101 12 [1,3,0,0,5,0,6,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step198282 : Forces 13 101 12 [1,3,11,0,5,0,6,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step198283 : Forces 13 101 12 [1,3,0,11,5,0,6,10,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step198284 : Forces 13 101 12 [1,3,0,0,5,11,6,10,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step288104 : Forces 13 101 13 [1,3,0,0,5,0,6,10,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step288105 : Forces 13 101 13 [1,3,12,0,5,0,6,10,11,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step288106 : Forces 13 101 13 [1,3,0,12,5,0,6,10,11,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step288107 : Forces 13 101 13 [1,3,0,0,5,12,6,10,11,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step198285 : Forces 13 101 12 [1,3,0,0,5,0,6,10,11,8,7,2] [] Required := by
  refine splitGap ?_ step288104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288105⟩, step288106⟩, True.intro⟩, step288107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124437 : Forces 13 101 11 [1,3,0,0,5,0,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step198281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198282⟩, step198283⟩, True.intro⟩, step198284⟩, True.intro⟩, True.intro⟩, step198285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198286 : Forces 13 101 12 [1,3,0,0,5,0,6,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step198287 : Forces 13 101 12 [1,3,11,0,5,0,6,0,10,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step288108 : Forces 13 101 13 [1,3,0,11,5,0,6,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step288109 : Forces 13 101 13 [1,3,12,11,5,0,6,0,10,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step288110 : Forces 13 101 13 [1,3,0,11,5,12,6,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step288111 : Forces 13 101 13 [1,3,0,11,5,0,6,12,10,8,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step198288 : Forces 13 101 12 [1,3,0,11,5,0,6,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step288108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288109⟩, True.intro⟩, True.intro⟩, step288110⟩, True.intro⟩, step288111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198289 : Forces 13 101 12 [1,3,0,0,5,11,6,0,10,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step198290 : Forces 13 101 12 [1,3,0,0,5,0,6,11,10,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step124438 : Forces 13 101 11 [1,3,0,0,5,0,6,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step198286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198287⟩, step198288⟩, True.intro⟩, step198289⟩, True.intro⟩, step198290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68116 : Forces 13 101 10 [1,3,0,0,5,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step124433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124434⟩, step124435⟩, True.intro⟩, step124436⟩, True.intro⟩, step124437⟩, step124438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32029 : Forces 13 101 9 [1,3,0,0,5,0,6,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step68116
  decide +kernel

theorem step14411 : Forces 13 101 8 [1,3,0,0,5,0,0,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step32030 : Forces 13 101 9 [1,3,7,0,5,0,0,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831478a41852082902),(1,p 0xcb2c92941344731468841842082102),(1,p 0xcb299294113c63142908)] ?_
  decide +kernel

theorem step32031 : Forces 13 101 9 [1,3,7,8,5,0,0,6,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c83143988),(1,p 0xcb2c9294134473143188),(1,p 0x6594c94a089e318a)] ?_
  decide +kernel

theorem step32032 : Forces 13 101 9 [1,3,7,0,5,8,0,6,0,0,0,2] [] Required := by
  refine priced 10003 [(455,p 0x65964c4a0a92730939468c41862083102),(454,p 0x65954a4a0990730839468c41852082902),(2273,p 0x195494a439ce)] ?_
  decide +kernel

theorem step68117 : Forces 13 101 10 [1,3,7,0,5,0,8,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step68118 : Forces 13 101 10 [1,3,7,9,5,0,8,6,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step68119 : Forces 13 101 10 [1,3,7,0,5,9,8,6,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step68120 : Forces 13 101 10 [1,3,7,0,5,0,8,6,9,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a48c520528e4c931478a41852082902),(1667,p 0xc94a5063182108)] ?_
  decide +kernel

theorem step288112 : Forces 13 101 13 [1,3,7,0,5,0,8,6,0,9,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step288113 : Forces 13 101 13 [1,3,7,12,5,0,8,6,0,9,0,2] [] Required := by
  refine priced 10000 [(411,p 0x64c5a8c98940a49c99062863103186),(222,p 0x64c5a8c98940949c99062863103186),(126,p 0x3262d464b4a04a4e4483143188),(159,p 0x19316a2e5250252722418a),(601,p 0xc98b513252822318a),(32,p 0x3262d44c94a0318c),(31,p 0x18b5894a4318c),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step368015 : Forces 13 101 14 [1,3,7,0,5,12,8,6,0,9,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step368016 : Forces 13 101 14 [1,3,7,13,5,12,8,6,0,9,0,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step368017 : Forces 13 101 14 [1,3,7,0,5,12,8,6,13,9,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a468a41852082902),(3,p 0x5ad6)] ?_
  decide +kernel

theorem step368018 : Forces 13 101 14 [1,3,7,0,5,12,8,6,0,9,13,2] [] Required := by
  refine priced 10000 [(1111,p 0xa94940949c68a41852082902),(4445,p 0x4a52)] ?_
  decide +kernel

theorem step288114 : Forces 13 101 13 [1,3,7,0,5,12,8,6,0,9,0,2] [] Required := by
  refine splitGap ?_ step368015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368017⟩, True.intro⟩, step368018⟩, True.intro⟩
  decide +kernel

theorem step288115 : Forces 13 101 13 [1,3,7,0,5,0,8,6,12,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d24c831468a41852082902),(1,p 0xc5ac318c)] ?_
  decide +kernel

theorem step288116 : Forces 13 101 13 [1,3,7,0,5,0,8,6,0,9,12,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step198291 : Forces 13 101 12 [1,3,7,0,5,0,8,6,0,9,0,2] [] Required := by
  refine splitGap ?_ step288112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288113⟩, True.intro⟩, step288114⟩, True.intro⟩, True.intro⟩, step288115⟩, True.intro⟩, step288116⟩, True.intro⟩
  decide +kernel

theorem step124439 : Forces 13 101 11 [1,3,7,0,5,0,8,6,0,9,0,2] [] Required := by
  refine advance 0 3 ?_ step198291
  decide +kernel

theorem step68121 : Forces 13 101 10 [1,3,7,0,5,0,8,6,0,9,0,2] [] Required := by
  refine advance 1 3 ?_ step124439
  decide +kernel

theorem step68122 : Forces 13 101 10 [1,3,7,0,5,0,8,6,0,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32033 : Forces 13 101 9 [1,3,7,0,5,0,8,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step68117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68118⟩, True.intro⟩, step68119⟩, True.intro⟩, True.intro⟩, step68120⟩, step68121⟩, step68122⟩, True.intro⟩
  decide +kernel

theorem step32034 : Forces 13 101 9 [1,3,7,0,5,0,0,6,8,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314918a4154c831468c41852082902),(834,p 0xc94a5113463142108),(833,p 0x3252943c63182108)] ?_
  decide +kernel

theorem step68123 : Forces 13 101 10 [1,3,7,0,5,0,0,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step68124 : Forces 13 101 10 [1,3,7,9,5,0,0,6,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step288117 : Forces 13 101 13 [1,3,7,0,5,9,0,6,0,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step288118 : Forces 13 101 13 [1,3,7,12,5,9,0,6,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step368019 : Forces 13 101 14 [1,3,7,0,5,9,12,6,0,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step368020 : Forces 13 101 14 [1,3,7,13,5,9,12,6,0,8,0,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step368021 : Forces 13 101 14 [1,3,7,0,5,9,12,6,13,8,0,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step368022 : Forces 13 101 14 [1,3,7,0,5,9,12,6,0,8,13,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step288119 : Forces 13 101 13 [1,3,7,0,5,9,12,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step368019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368021⟩, True.intro⟩, step368022⟩, True.intro⟩
  decide +kernel

theorem step288120 : Forces 13 101 13 [1,3,7,0,5,9,0,6,12,8,0,2] [] Required := by
  refine priced 9998 [(769,p 0x19316a18b48c5a0a92730939478c41862083102),(1539,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step288121 : Forces 13 101 13 [1,3,7,0,5,9,0,6,0,8,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step198292 : Forces 13 101 12 [1,3,7,0,5,9,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step288117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288118⟩, True.intro⟩, True.intro⟩, step288119⟩, True.intro⟩, step288120⟩, True.intro⟩, step288121⟩, True.intro⟩
  decide +kernel

theorem step124440 : Forces 13 101 11 [1,3,7,0,5,9,0,6,0,8,0,2] [] Required := by
  refine advance 0 3 ?_ step198292
  decide +kernel

theorem step68125 : Forces 13 101 10 [1,3,7,0,5,9,0,6,0,8,0,2] [] Required := by
  refine advance 1 3 ?_ step124440
  decide +kernel

theorem step288122 : Forces 13 101 13 [1,3,7,0,5,0,9,6,0,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step288123 : Forces 13 101 13 [1,3,7,12,5,0,9,6,0,8,0,2] [] Required := by
  refine priced 10000 [(411,p 0x64c5a8c98940a49c99062863103186),(222,p 0x64c5a8c98940949c99062863103186),(126,p 0x3262d464b4a04a4e4483143188),(159,p 0x19316a2e5250252722418a),(601,p 0xc98b513252822318a),(32,p 0x3262d44c94a0318c),(31,p 0x18b5894a4318c),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step368023 : Forces 13 101 14 [1,3,7,0,5,12,9,6,0,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step368024 : Forces 13 101 14 [1,3,7,13,5,12,9,6,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c),(1,p 0x3262d46494a04a4e),(1,p 0x19316a264a50)] ?_
  decide +kernel

theorem step368025 : Forces 13 101 14 [1,3,7,0,5,12,9,6,13,8,0,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step368026 : Forces 13 101 14 [1,3,7,0,5,12,9,6,0,8,13,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step288124 : Forces 13 101 13 [1,3,7,0,5,12,9,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step368023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368025⟩, True.intro⟩, step368026⟩, True.intro⟩
  decide +kernel

theorem step288125 : Forces 13 101 13 [1,3,7,0,5,0,9,6,12,8,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c831468a41852082902),(556,p 0xc5ac318c)] ?_
  decide +kernel

theorem step368027 : Forces 13 101 14 [1,3,7,0,5,0,9,6,0,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step368028 : Forces 13 101 14 [1,3,7,13,5,0,9,6,0,8,12,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step368029 : Forces 13 101 14 [1,3,7,0,5,13,9,6,0,8,12,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step368030 : Forces 13 101 14 [1,3,7,0,5,0,9,6,13,8,12,2] [] Required := by
  refine priced 9 [(1,p 0x44831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step288126 : Forces 13 101 13 [1,3,7,0,5,0,9,6,0,8,12,2] [] Required := by
  refine splitGap ?_ step368027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368028⟩, True.intro⟩, step368029⟩, True.intro⟩, True.intro⟩, step368030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198293 : Forces 13 101 12 [1,3,7,0,5,0,9,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step288122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288123⟩, True.intro⟩, step288124⟩, True.intro⟩, True.intro⟩, step288125⟩, True.intro⟩, step288126⟩, True.intro⟩
  decide +kernel

theorem step124441 : Forces 13 101 11 [1,3,7,0,5,0,9,6,0,8,0,2] [] Required := by
  refine advance 0 3 ?_ step198293
  decide +kernel

theorem step68126 : Forces 13 101 10 [1,3,7,0,5,0,9,6,0,8,0,2] [] Required := by
  refine advance 1 3 ?_ step124441
  decide +kernel

theorem step68127 : Forces 13 101 10 [1,3,7,0,5,0,0,6,9,8,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x3262d4316918b4154c831468a41852082902),(526,p 0xc96b50f3463142108),(526,p 0x318c)] ?_
  decide +kernel

theorem step68128 : Forces 13 101 10 [1,3,7,0,5,0,0,6,0,8,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32035 : Forces 13 101 9 [1,3,7,0,5,0,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step68123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68124⟩, True.intro⟩, step68125⟩, step68126⟩, True.intro⟩, step68127⟩, True.intro⟩, step68128⟩, True.intro⟩
  decide +kernel

theorem step32036 : Forces 13 101 9 [1,3,7,0,5,0,0,6,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step14412 : Forces 13 101 8 [1,3,7,0,5,0,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step32030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32031⟩, True.intro⟩, step32032⟩, step32033⟩, True.intro⟩, step32034⟩, step32035⟩, step32036⟩, True.intro⟩
  decide +kernel

end Pure13L101
