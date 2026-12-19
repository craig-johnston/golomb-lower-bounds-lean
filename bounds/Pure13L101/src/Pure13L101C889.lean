import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32686 : Forces 13 101 9 [1,3,0,0,7,0,5,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step69973 : Forces 13 101 10 [1,3,8,0,7,0,5,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step69974 : Forces 13 101 10 [1,3,8,9,7,0,5,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step127255 : Forces 13 101 11 [1,3,8,0,7,9,5,0,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step127256 : Forces 13 101 11 [1,3,8,10,7,9,5,0,6,0,0,2] [] Required := by
  refine collision 1 4 4 7 21 ?_
  decide +kernel

theorem step127257 : Forces 13 101 11 [1,3,8,0,7,9,5,10,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step127258 : Forces 13 101 11 [1,3,8,0,7,9,5,0,6,10,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step127259 : Forces 13 101 11 [1,3,8,0,7,9,5,0,6,0,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step69975 : Forces 13 101 10 [1,3,8,0,7,9,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step127255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127257⟩, True.intro⟩, step127258⟩, step127259⟩, True.intro⟩
  decide +kernel

theorem step69976 : Forces 13 101 10 [1,3,8,0,7,0,5,9,6,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a48c520528e4c931478a41852082902),(1667,p 0xc94a5063182108)] ?_
  decide +kernel

theorem step127260 : Forces 13 101 11 [1,3,8,0,7,0,5,0,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step127261 : Forces 13 101 11 [1,3,8,10,7,0,5,0,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step127262 : Forces 13 101 11 [1,3,8,0,7,10,5,0,6,9,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step127263 : Forces 13 101 11 [1,3,8,0,7,0,5,10,6,9,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step127264 : Forces 13 101 11 [1,3,8,0,7,0,5,0,6,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step69977 : Forces 13 101 10 [1,3,8,0,7,0,5,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step127260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127261⟩, True.intro⟩, step127262⟩, True.intro⟩, step127263⟩, True.intro⟩, True.intro⟩, step127264⟩, True.intro⟩
  decide +kernel

theorem step69978 : Forces 13 101 10 [1,3,8,0,7,0,5,0,6,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32687 : Forces 13 101 9 [1,3,8,0,7,0,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step69973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69974⟩, True.intro⟩, step69975⟩, True.intro⟩, step69976⟩, True.intro⟩, step69977⟩, step69978⟩, True.intro⟩
  decide +kernel

theorem step69979 : Forces 13 101 10 [1,3,0,8,7,0,5,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step69980 : Forces 13 101 10 [1,3,9,8,7,0,5,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step127265 : Forces 13 101 11 [1,3,0,8,7,9,5,0,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step127266 : Forces 13 101 11 [1,3,10,8,7,9,5,0,6,0,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step127267 : Forces 13 101 11 [1,3,0,8,7,9,5,10,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step127268 : Forces 13 101 11 [1,3,0,8,7,9,5,0,6,10,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step201379 : Forces 13 101 12 [1,3,0,8,7,9,5,0,6,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step201380 : Forces 13 101 12 [1,3,11,8,7,9,5,0,6,0,10,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step201381 : Forces 13 101 12 [1,3,0,8,7,9,5,11,6,0,10,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step201382 : Forces 13 101 12 [1,3,0,8,7,9,5,0,6,11,10,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step127269 : Forces 13 101 11 [1,3,0,8,7,9,5,0,6,0,10,2] [] Required := by
  refine splitGap ?_ step201379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201381⟩, True.intro⟩, step201382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69981 : Forces 13 101 10 [1,3,0,8,7,9,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step127265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127267⟩, True.intro⟩, step127268⟩, step127269⟩, True.intro⟩
  decide +kernel

theorem step69982 : Forces 13 101 10 [1,3,0,8,7,0,5,9,6,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step69983 : Forces 13 101 10 [1,3,0,8,7,0,5,0,6,9,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step127270 : Forces 13 101 11 [1,3,0,8,7,0,5,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step127271 : Forces 13 101 11 [1,3,10,8,7,0,5,0,6,0,9,2] [] Required := by
  refine priced 33 [(2,p 0x193149264a0e4473143188),(5,p 0xc94a49325071e318a),(1,p 0x52944c841c398c)] ?_
  decide +kernel

theorem step127272 : Forces 13 101 11 [1,3,0,8,7,10,5,0,6,0,9,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step127273 : Forces 13 101 11 [1,3,0,8,7,0,5,10,6,0,9,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step291963 : Forces 13 101 13 [1,3,0,8,7,0,5,0,6,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291964 : Forces 13 101 13 [1,3,12,8,7,0,5,0,6,10,9,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step291965 : Forces 13 101 13 [1,3,0,8,7,12,5,0,6,10,9,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step291966 : Forces 13 101 13 [1,3,0,8,7,0,5,12,6,10,9,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step201383 : Forces 13 101 12 [1,3,0,8,7,0,5,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step291963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291964⟩, True.intro⟩, True.intro⟩, step291965⟩, True.intro⟩, step291966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127274 : Forces 13 101 11 [1,3,0,8,7,0,5,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step201383
  decide +kernel

theorem step69984 : Forces 13 101 10 [1,3,0,8,7,0,5,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step127270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127271⟩, True.intro⟩, True.intro⟩, step127272⟩, True.intro⟩, step127273⟩, True.intro⟩, step127274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32688 : Forces 13 101 9 [1,3,0,8,7,0,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step69979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69980⟩, True.intro⟩, True.intro⟩, step69981⟩, True.intro⟩, step69982⟩, True.intro⟩, step69983⟩, step69984⟩, True.intro⟩
  decide +kernel

theorem step69985 : Forces 13 101 10 [1,3,0,0,7,8,5,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step69986 : Forces 13 101 10 [1,3,9,0,7,8,5,0,6,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step127275 : Forces 13 101 11 [1,3,0,9,7,8,5,0,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step127276 : Forces 13 101 11 [1,3,10,9,7,8,5,0,6,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step127277 : Forces 13 101 11 [1,3,0,9,7,8,5,10,6,0,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step127278 : Forces 13 101 11 [1,3,0,9,7,8,5,0,6,10,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step201384 : Forces 13 101 12 [1,3,0,9,7,8,5,0,6,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step201385 : Forces 13 101 12 [1,3,11,9,7,8,5,0,6,0,10,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step201386 : Forces 13 101 12 [1,3,0,9,7,8,5,11,6,0,10,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step201387 : Forces 13 101 12 [1,3,0,9,7,8,5,0,6,11,10,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step127279 : Forces 13 101 11 [1,3,0,9,7,8,5,0,6,0,10,2] [] Required := by
  refine splitGap ?_ step201384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201386⟩, True.intro⟩, step201387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69987 : Forces 13 101 10 [1,3,0,9,7,8,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step127275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127277⟩, True.intro⟩, step127278⟩, step127279⟩, True.intro⟩
  decide +kernel

theorem step69988 : Forces 13 101 10 [1,3,0,0,7,8,5,9,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step69989 : Forces 13 101 10 [1,3,0,0,7,8,5,0,6,9,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step127280 : Forces 13 101 11 [1,3,0,0,7,8,5,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step127281 : Forces 13 101 11 [1,3,10,0,7,8,5,0,6,0,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step291967 : Forces 13 101 13 [1,3,0,10,7,8,5,0,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291968 : Forces 13 101 13 [1,3,12,10,7,8,5,0,6,0,9,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step291969 : Forces 13 101 13 [1,3,0,10,7,8,5,12,6,0,9,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step415010 : Forces 13 101 15 [1,3,0,10,7,8,5,0,6,12,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step415011 : Forces 13 101 15 [1,3,14,10,7,8,5,0,6,12,9,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step415012 : Forces 13 101 15 [1,3,0,10,7,8,5,14,6,12,9,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step370807 : Forces 13 101 14 [1,3,0,10,7,8,5,0,6,12,9,2] [] Required := by
  refine splitGap ?_ step415010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291970 : Forces 13 101 13 [1,3,0,10,7,8,5,0,6,12,9,2] [] Required := by
  refine advance 5 7 ?_ step370807
  decide +kernel

theorem step201388 : Forces 13 101 12 [1,3,0,10,7,8,5,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step291967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291969⟩, True.intro⟩, step291970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127282 : Forces 13 101 11 [1,3,0,10,7,8,5,0,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step201388
  decide +kernel

theorem step127283 : Forces 13 101 11 [1,3,0,0,7,8,5,10,6,0,9,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step291971 : Forces 13 101 13 [1,3,0,0,7,8,5,0,6,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step291972 : Forces 13 101 13 [1,3,12,0,7,8,5,0,6,10,9,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step291973 : Forces 13 101 13 [1,3,0,12,7,8,5,0,6,10,9,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step291974 : Forces 13 101 13 [1,3,0,0,7,8,5,12,6,10,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step201389 : Forces 13 101 12 [1,3,0,0,7,8,5,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step291971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291972⟩, step291973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127284 : Forces 13 101 11 [1,3,0,0,7,8,5,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step201389
  decide +kernel

theorem step69990 : Forces 13 101 10 [1,3,0,0,7,8,5,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step127280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127281⟩, step127282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127283⟩, True.intro⟩, step127284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32689 : Forces 13 101 9 [1,3,0,0,7,8,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step69985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69986⟩, step69987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69988⟩, True.intro⟩, step69989⟩, step69990⟩, True.intro⟩
  decide +kernel

theorem step69991 : Forces 13 101 10 [1,3,0,0,7,0,5,8,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c520990628f2c518828c2),(1,p 0x1964c52488e628d24418820c2),(1,p 0x64c52878c628b1c318818c2)] ?_
  decide +kernel

theorem step69992 : Forces 13 101 10 [1,3,9,0,7,0,5,8,6,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step69993 : Forces 13 101 10 [1,3,0,9,7,0,5,8,6,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step69994 : Forces 13 101 10 [1,3,0,0,7,9,5,8,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step69995 : Forces 13 101 10 [1,3,0,0,7,0,5,8,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step127285 : Forces 13 101 11 [1,3,0,0,7,0,5,8,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step127286 : Forces 13 101 11 [1,3,10,0,7,0,5,8,6,0,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step127287 : Forces 13 101 11 [1,3,0,10,7,0,5,8,6,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step127288 : Forces 13 101 11 [1,3,0,0,7,10,5,8,6,0,9,2] [] Required := by
  refine priced 10004 [(667,p 0xc98a48c520628e294614a29134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step127289 : Forces 13 101 11 [1,3,0,0,7,0,5,8,6,10,9,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step69996 : Forces 13 101 10 [1,3,0,0,7,0,5,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step127285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127286⟩, step127287⟩, True.intro⟩, step127288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32690 : Forces 13 101 9 [1,3,0,0,7,0,5,8,6,0,0,2] [] Required := by
  refine splitGap ?_ step69991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69992⟩, step69993⟩, True.intro⟩, step69994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69995⟩, step69996⟩, True.intro⟩
  decide +kernel

theorem step69997 : Forces 13 101 10 [1,3,0,0,7,0,5,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step127290 : Forces 13 101 11 [1,3,9,0,7,0,5,0,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step127291 : Forces 13 101 11 [1,3,9,10,7,0,5,0,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step201390 : Forces 13 101 12 [1,3,9,0,7,10,5,0,6,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step201391 : Forces 13 101 12 [1,3,9,11,7,10,5,0,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step201392 : Forces 13 101 12 [1,3,9,0,7,10,5,11,6,8,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step201393 : Forces 13 101 12 [1,3,9,0,7,10,5,0,6,8,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step127292 : Forces 13 101 11 [1,3,9,0,7,10,5,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step201390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step201391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201392⟩, True.intro⟩, True.intro⟩, step201393⟩, True.intro⟩
  decide +kernel

theorem step127293 : Forces 13 101 11 [1,3,9,0,7,0,5,10,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step127294 : Forces 13 101 11 [1,3,9,0,7,0,5,0,6,8,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step69998 : Forces 13 101 10 [1,3,9,0,7,0,5,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step127290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127291⟩, True.intro⟩, step127292⟩, True.intro⟩, step127293⟩, True.intro⟩, True.intro⟩, step127294⟩, True.intro⟩
  decide +kernel

theorem step127295 : Forces 13 101 11 [1,3,0,9,7,0,5,0,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step127296 : Forces 13 101 11 [1,3,10,9,7,0,5,0,6,8,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step201394 : Forces 13 101 12 [1,3,0,9,7,10,5,0,6,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step201395 : Forces 13 101 12 [1,3,11,9,7,10,5,0,6,8,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step201396 : Forces 13 101 12 [1,3,0,9,7,10,5,11,6,8,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step291975 : Forces 13 101 13 [1,3,0,9,7,10,5,0,6,8,11,2] [12] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step291976 : Forces 13 101 13 [1,3,12,9,7,10,5,0,6,8,11,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step291977 : Forces 13 101 13 [1,3,0,9,7,10,5,12,6,8,11,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step201397 : Forces 13 101 12 [1,3,0,9,7,10,5,0,6,8,11,2] [] Required := by
  refine splitGap ?_ step291975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127297 : Forces 13 101 11 [1,3,0,9,7,10,5,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step201394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201396⟩, True.intro⟩, True.intro⟩, step201397⟩, True.intro⟩
  decide +kernel

theorem step127298 : Forces 13 101 11 [1,3,0,9,7,0,5,10,6,8,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step201398 : Forces 13 101 12 [1,3,0,9,7,0,5,0,6,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201399 : Forces 13 101 12 [1,3,11,9,7,0,5,0,6,8,10,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step201400 : Forces 13 101 12 [1,3,0,9,7,11,5,0,6,8,10,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step201401 : Forces 13 101 12 [1,3,0,9,7,0,5,11,6,8,10,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step127299 : Forces 13 101 11 [1,3,0,9,7,0,5,0,6,8,10,2] [] Required := by
  refine splitGap ?_ step201398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201399⟩, True.intro⟩, True.intro⟩, step201400⟩, True.intro⟩, step201401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69999 : Forces 13 101 10 [1,3,0,9,7,0,5,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step127295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127296⟩, True.intro⟩, True.intro⟩, step127297⟩, True.intro⟩, step127298⟩, True.intro⟩, True.intro⟩, step127299⟩, True.intro⟩
  decide +kernel

theorem step70000 : Forces 13 101 10 [1,3,0,0,7,9,5,0,6,8,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step70001 : Forces 13 101 10 [1,3,0,0,7,0,5,9,6,8,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step127300 : Forces 13 101 11 [1,3,0,0,7,0,5,0,6,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step127301 : Forces 13 101 11 [1,3,10,0,7,0,5,0,6,8,9,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step127302 : Forces 13 101 11 [1,3,0,10,7,0,5,0,6,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step127303 : Forces 13 101 11 [1,3,0,0,7,10,5,0,6,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step127304 : Forces 13 101 11 [1,3,0,0,7,0,5,10,6,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step70002 : Forces 13 101 10 [1,3,0,0,7,0,5,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step127300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127301⟩, step127302⟩, True.intro⟩, step127303⟩, True.intro⟩, step127304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32691 : Forces 13 101 9 [1,3,0,0,7,0,5,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step69997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69998⟩, step69999⟩, True.intro⟩, step70000⟩, True.intro⟩, step70001⟩, True.intro⟩, True.intro⟩, step70002⟩, True.intro⟩
  decide +kernel

theorem step70003 : Forces 13 101 10 [1,3,0,0,7,0,5,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step201402 : Forces 13 101 12 [1,3,9,0,7,0,5,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step201403 : Forces 13 101 12 [1,3,9,11,7,0,5,0,6,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step415013 : Forces 13 101 15 [1,3,9,0,7,11,5,0,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step415014 : Forces 13 101 15 [1,3,9,14,7,11,5,0,6,0,8,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step436731 : Forces 13 101 16 [1,3,9,0,7,11,5,14,6,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449650 : Forces 13 101 18 [1,3,9,15,7,11,5,14,6,0,8,2] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449651 : Forces 13 101 18 [1,3,9,15,7,11,5,14,6,17,8,2] [] Required := by
  refine collision 1 4 9 12 27 ?_
  decide +kernel

theorem step446026 : Forces 13 101 17 [1,3,9,15,7,11,5,14,6,0,8,2] [] Required := by
  refine splitGap ?_ step449650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436732 : Forces 13 101 16 [1,3,9,15,7,11,5,14,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step446026
  decide +kernel

theorem step436733 : Forces 13 101 16 [1,3,9,0,7,11,5,14,6,15,8,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step415015 : Forces 13 101 15 [1,3,9,0,7,11,5,14,6,0,8,2] [] Required := by
  refine splitGap ?_ step436731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436734 : Forces 13 101 16 [1,3,9,0,7,11,5,0,6,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step436735 : Forces 13 101 16 [1,3,9,15,7,11,5,0,6,14,8,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step436736 : Forces 13 101 16 [1,3,9,0,7,11,5,15,6,14,8,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step415016 : Forces 13 101 15 [1,3,9,0,7,11,5,0,6,14,8,2] [] Required := by
  refine splitGap ?_ step436734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370808 : Forces 13 101 14 [1,3,9,0,7,11,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step415013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415015⟩, True.intro⟩, step415016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291978 : Forces 13 101 13 [1,3,9,0,7,11,5,0,6,0,8,2] [] Required := by
  refine advance 0 3 ?_ step370808
  decide +kernel

theorem step201404 : Forces 13 101 12 [1,3,9,0,7,11,5,0,6,0,8,2] [] Required := by
  refine advance 1 3 ?_ step291978
  decide +kernel

theorem step415017 : Forces 13 101 15 [1,3,9,0,7,0,5,11,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step436737 : Forces 13 101 16 [1,3,9,14,7,0,5,11,6,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step436738 : Forces 13 101 16 [1,3,9,14,7,15,5,11,6,0,8,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step436739 : Forces 13 101 16 [1,3,9,14,7,0,5,11,6,15,8,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step415018 : Forces 13 101 15 [1,3,9,14,7,0,5,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step436737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436740 : Forces 13 101 16 [1,3,9,0,7,14,5,11,6,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436741 : Forces 13 101 16 [1,3,9,15,7,14,5,11,6,0,8,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step436742 : Forces 13 101 16 [1,3,9,0,7,14,5,11,6,15,8,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step415019 : Forces 13 101 15 [1,3,9,0,7,14,5,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step436740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415020 : Forces 13 101 15 [1,3,9,0,7,0,5,11,6,14,8,2] [] Required := by
  refine collision 6 9 9 11 22 ?_
  decide +kernel

theorem step370809 : Forces 13 101 14 [1,3,9,0,7,0,5,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step415017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415018⟩, True.intro⟩, step415019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291979 : Forces 13 101 13 [1,3,9,0,7,0,5,11,6,0,8,2] [] Required := by
  refine advance 0 3 ?_ step370809
  decide +kernel

theorem step201405 : Forces 13 101 12 [1,3,9,0,7,0,5,11,6,0,8,2] [] Required := by
  refine advance 1 3 ?_ step291979
  decide +kernel

theorem step415021 : Forces 13 101 15 [1,3,9,0,7,0,5,0,6,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step415022 : Forces 13 101 15 [1,3,9,14,7,0,5,0,6,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step415023 : Forces 13 101 15 [1,3,9,0,7,14,5,0,6,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step415024 : Forces 13 101 15 [1,3,9,0,7,0,5,14,6,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step370810 : Forces 13 101 14 [1,3,9,0,7,0,5,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step415021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415022⟩, True.intro⟩, step415023⟩, True.intro⟩, step415024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291980 : Forces 13 101 13 [1,3,9,0,7,0,5,0,6,11,8,2] [] Required := by
  refine advance 0 3 ?_ step370810
  decide +kernel

theorem step201406 : Forces 13 101 12 [1,3,9,0,7,0,5,0,6,11,8,2] [] Required := by
  refine advance 1 3 ?_ step291980
  decide +kernel

theorem step127305 : Forces 13 101 11 [1,3,9,0,7,0,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step201402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step201403⟩, True.intro⟩, step201404⟩, True.intro⟩, step201405⟩, True.intro⟩, step201406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70004 : Forces 13 101 10 [1,3,9,0,7,0,5,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127305
  decide +kernel

theorem step201407 : Forces 13 101 12 [1,3,0,9,7,0,5,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201408 : Forces 13 101 12 [1,3,11,9,7,0,5,0,6,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step201409 : Forces 13 101 12 [1,3,0,9,7,11,5,0,6,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step201410 : Forces 13 101 12 [1,3,0,9,7,0,5,11,6,0,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step291981 : Forces 13 101 13 [1,3,0,9,7,0,5,0,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291982 : Forces 13 101 13 [1,3,12,9,7,0,5,0,6,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step291983 : Forces 13 101 13 [1,3,0,9,7,12,5,0,6,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step291984 : Forces 13 101 13 [1,3,0,9,7,0,5,12,6,11,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step201411 : Forces 13 101 12 [1,3,0,9,7,0,5,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step291981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291982⟩, True.intro⟩, True.intro⟩, step291983⟩, True.intro⟩, step291984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127306 : Forces 13 101 11 [1,3,0,9,7,0,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step201407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201408⟩, True.intro⟩, True.intro⟩, step201409⟩, True.intro⟩, step201410⟩, True.intro⟩, step201411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70005 : Forces 13 101 10 [1,3,0,9,7,0,5,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127306
  decide +kernel

theorem step201412 : Forces 13 101 12 [1,3,0,0,7,9,5,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step201413 : Forces 13 101 12 [1,3,11,0,7,9,5,0,6,0,8,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step291985 : Forces 13 101 13 [1,3,0,11,7,9,5,0,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291986 : Forces 13 101 13 [1,3,12,11,7,9,5,0,6,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step291987 : Forces 13 101 13 [1,3,0,11,7,9,5,12,6,0,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step291988 : Forces 13 101 13 [1,3,0,11,7,9,5,0,6,12,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step201414 : Forces 13 101 12 [1,3,0,11,7,9,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step291985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291987⟩, True.intro⟩, step291988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201415 : Forces 13 101 12 [1,3,0,0,7,9,5,11,6,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step201416 : Forces 13 101 12 [1,3,0,0,7,9,5,0,6,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step127307 : Forces 13 101 11 [1,3,0,0,7,9,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step201412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201413⟩, step201414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201415⟩, True.intro⟩, step201416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70006 : Forces 13 101 10 [1,3,0,0,7,9,5,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127307
  decide +kernel

theorem step201417 : Forces 13 101 12 [1,3,0,0,7,0,5,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step201418 : Forces 13 101 12 [1,3,11,0,7,0,5,9,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step291989 : Forces 13 101 13 [1,3,0,11,7,0,5,9,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step291990 : Forces 13 101 13 [1,3,12,11,7,0,5,9,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step291991 : Forces 13 101 13 [1,3,0,11,7,12,5,9,6,0,8,2] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step291992 : Forces 13 101 13 [1,3,0,11,7,0,5,9,6,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step201419 : Forces 13 101 12 [1,3,0,11,7,0,5,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step291989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291990⟩, True.intro⟩, True.intro⟩, step291991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291993 : Forces 13 101 13 [1,3,0,0,7,11,5,9,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step291994 : Forces 13 101 13 [1,3,12,0,7,11,5,9,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step291995 : Forces 13 101 13 [1,3,0,12,7,11,5,9,6,0,8,2] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step291996 : Forces 13 101 13 [1,3,0,0,7,11,5,9,6,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step201420 : Forces 13 101 12 [1,3,0,0,7,11,5,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step291993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291994⟩, step291995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201421 : Forces 13 101 12 [1,3,0,0,7,0,5,9,6,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step127308 : Forces 13 101 11 [1,3,0,0,7,0,5,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step201417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201418⟩, step201419⟩, True.intro⟩, step201420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70007 : Forces 13 101 10 [1,3,0,0,7,0,5,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127308
  decide +kernel

theorem step201422 : Forces 13 101 12 [1,3,0,0,7,0,5,0,6,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step201423 : Forces 13 101 12 [1,3,11,0,7,0,5,0,6,9,8,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step291997 : Forces 13 101 13 [1,3,0,11,7,0,5,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291998 : Forces 13 101 13 [1,3,12,11,7,0,5,0,6,9,8,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step291999 : Forces 13 101 13 [1,3,0,11,7,12,5,0,6,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step292000 : Forces 13 101 13 [1,3,0,11,7,0,5,12,6,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step201424 : Forces 13 101 12 [1,3,0,11,7,0,5,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step291997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291998⟩, True.intro⟩, True.intro⟩, step291999⟩, True.intro⟩, step292000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201425 : Forces 13 101 12 [1,3,0,0,7,11,5,0,6,9,8,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step201426 : Forces 13 101 12 [1,3,0,0,7,0,5,11,6,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step127309 : Forces 13 101 11 [1,3,0,0,7,0,5,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step201422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201423⟩, step201424⟩, True.intro⟩, step201425⟩, True.intro⟩, step201426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70008 : Forces 13 101 10 [1,3,0,0,7,0,5,0,6,9,8,2] [] Required := by
  refine advance 10 12 ?_ step127309
  decide +kernel

theorem step32692 : Forces 13 101 9 [1,3,0,0,7,0,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step70003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70004⟩, step70005⟩, True.intro⟩, step70006⟩, True.intro⟩, step70007⟩, True.intro⟩, step70008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14550 : Forces 13 101 8 [1,3,0,0,7,0,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step32686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32687⟩, step32688⟩, True.intro⟩, step32689⟩, True.intro⟩, step32690⟩, True.intro⟩, step32691⟩, step32692⟩, True.intro⟩
  decide +kernel

end Pure13L101
