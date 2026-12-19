import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10789 : Forces 13 101 8 [1,2,0,0,0,5,6,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f2c518828c2),(1,p 0x196594c941c420c3cd24418820c2),(1,p 0xcb29a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step10790 : Forces 13 101 8 [1,2,7,0,0,5,6,0,0,0,0,4] [] Required := by
  refine priced 10001 [(26,p 0xcb2cb2520e29062678e41872083902),(233,p 0xcb2caa520e25062258841842082102),(1684,p 0xcb2aa6420e21061e58841842082102),(829,p 0x6554c8420314a)] ?_
  decide +kernel

theorem step23446 : Forces 13 101 9 [1,2,0,7,0,5,6,0,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step23447 : Forces 13 101 9 [1,2,8,7,0,5,6,0,0,0,0,4] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step23448 : Forces 13 101 9 [1,2,0,7,8,5,6,0,0,0,0,4] [] Required := by
  refine priced 10005 [(667,p 0x659659290714830941442083c718838c2),(666,p 0x64a5284210)] ?_
  decide +kernel

theorem step23449 : Forces 13 101 9 [1,2,0,7,0,5,6,8,0,0,0,4] [] Required := by
  refine priced 10002 [(833,p 0x65964a4a04a4e252622394824418820c2),(834,p 0x32caa4a5025271e314824418820c2),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step23450 : Forces 13 101 9 [1,2,0,7,0,5,6,0,8,0,0,4] [] Required := by
  refine priced 10002 [(476,p 0x65931492a520e25062239482c518828c2),(476,p 0x65931492a4a0e25061e394824418820c2),(477,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step52434 : Forces 13 101 10 [1,2,0,7,0,5,6,0,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step52435 : Forces 13 101 10 [1,2,9,7,0,5,6,0,0,8,0,4] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step52436 : Forces 13 101 10 [1,2,0,7,9,5,6,0,0,8,0,4] [] Required := by
  refine priced 10002 [(139,p 0x3262d46592d07148309414420834618830c2),(417,p 0x3262d46572907128308414420834618830c2),(555,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step52437 : Forces 13 101 10 [1,2,0,7,0,5,6,9,0,8,0,4] [] Required := by
  refine priced 6 [(1,p 0x19316a2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step52438 : Forces 13 101 10 [1,2,0,7,0,5,6,0,9,8,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step103424 : Forces 13 101 11 [1,2,0,7,0,5,6,0,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step103425 : Forces 13 101 11 [1,2,10,7,0,5,6,0,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103426 : Forces 13 101 11 [1,2,0,7,10,5,6,0,0,8,9,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step103427 : Forces 13 101 11 [1,2,0,7,0,5,6,10,0,8,9,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step103428 : Forces 13 101 11 [1,2,0,7,0,5,6,0,10,8,9,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52439 : Forces 13 101 10 [1,2,0,7,0,5,6,0,0,8,9,4] [] Required := by
  refine splitGap ?_ step103424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103425⟩, True.intro⟩, step103426⟩, True.intro⟩, True.intro⟩, step103427⟩, step103428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23451 : Forces 13 101 9 [1,2,0,7,0,5,6,0,0,8,0,4] [] Required := by
  refine splitGap ?_ step52434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52435⟩, True.intro⟩, step52436⟩, True.intro⟩, True.intro⟩, step52437⟩, step52438⟩, True.intro⟩, step52439⟩, True.intro⟩
  decide +kernel

theorem step52440 : Forces 13 101 10 [1,2,0,7,0,5,6,0,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step52441 : Forces 13 101 10 [1,2,9,7,0,5,6,0,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52442 : Forces 13 101 10 [1,2,0,7,9,5,6,0,0,0,8,4] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step103429 : Forces 13 101 11 [1,2,0,7,0,5,6,9,0,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step103430 : Forces 13 101 11 [1,2,10,7,0,5,6,9,0,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103431 : Forces 13 101 11 [1,2,0,7,10,5,6,9,0,0,8,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step103432 : Forces 13 101 11 [1,2,0,7,0,5,6,9,10,0,8,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step350426 : Forces 13 101 14 [1,2,0,7,0,5,6,9,0,10,8,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350427 : Forces 13 101 14 [1,2,13,7,0,5,6,9,0,10,8,4] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step350428 : Forces 13 101 14 [1,2,0,7,13,5,6,9,0,10,8,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step350429 : Forces 13 101 14 [1,2,0,7,0,5,6,9,13,10,8,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step256820 : Forces 13 101 13 [1,2,0,7,0,5,6,9,0,10,8,4] [] Required := by
  refine splitGap ?_ step350426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350427⟩, True.intro⟩, step350428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169256 : Forces 13 101 12 [1,2,0,7,0,5,6,9,0,10,8,4] [] Required := by
  refine advance 10 12 ?_ step256820
  decide +kernel

theorem step103433 : Forces 13 101 11 [1,2,0,7,0,5,6,9,0,10,8,4] [] Required := by
  refine advance 5 7 ?_ step169256
  decide +kernel

theorem step52443 : Forces 13 101 10 [1,2,0,7,0,5,6,9,0,0,8,4] [] Required := by
  refine splitGap ?_ step103429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103430⟩, True.intro⟩, step103431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103432⟩, step103433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52444 : Forces 13 101 10 [1,2,0,7,0,5,6,0,9,0,8,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step103434 : Forces 13 101 11 [1,2,0,7,0,5,6,0,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step103435 : Forces 13 101 11 [1,2,10,7,0,5,6,0,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103436 : Forces 13 101 11 [1,2,0,7,10,5,6,0,0,9,8,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step103437 : Forces 13 101 11 [1,2,0,7,0,5,6,10,0,9,8,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step103438 : Forces 13 101 11 [1,2,0,7,0,5,6,0,10,9,8,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52445 : Forces 13 101 10 [1,2,0,7,0,5,6,0,0,9,8,4] [] Required := by
  refine splitGap ?_ step103434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103435⟩, True.intro⟩, step103436⟩, True.intro⟩, True.intro⟩, step103437⟩, step103438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23452 : Forces 13 101 9 [1,2,0,7,0,5,6,0,0,0,8,4] [] Required := by
  refine splitGap ?_ step52440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52441⟩, True.intro⟩, step52442⟩, True.intro⟩, True.intro⟩, step52443⟩, step52444⟩, step52445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10791 : Forces 13 101 8 [1,2,0,7,0,5,6,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step23446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23447⟩, True.intro⟩, step23448⟩, True.intro⟩, True.intro⟩, step23449⟩, step23450⟩, step23451⟩, step23452⟩, True.intro⟩
  decide +kernel

theorem step23453 : Forces 13 101 9 [1,2,0,0,7,5,6,0,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e250610828f2c518828c2),(1,p 0x659653250710830d24418820c2),(1,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step23454 : Forces 13 101 9 [1,2,8,0,7,5,6,0,0,0,0,4] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step23455 : Forces 13 101 9 [1,2,0,8,7,5,6,0,0,0,0,4] [] Required := by
  refine priced 10005 [(667,p 0x659659290714830941442083c718838c2),(666,p 0x64a5284210)] ?_
  decide +kernel

theorem step23456 : Forces 13 101 9 [1,2,0,0,7,5,6,8,0,0,0,4] [] Required := by
  refine priced 10002 [(152,p 0x65964c4a0624e312616929344818840c2),(101,p 0x65964c4a0624e2d2614929344818840c2),(151,p 0x65964c4a0624e2d2614929334618830c2),(1212,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step23457 : Forces 13 101 9 [1,2,0,0,7,5,6,0,8,0,0,4] [] Required := by
  refine priced 10000 [(476,p 0x6593149325a0e29061282913c718838c2),(953,p 0x1964a524990838b1c318818c2),(476,p 0x2e5294)] ?_
  decide +kernel

theorem step23458 : Forces 13 101 9 [1,2,0,0,7,5,6,0,0,8,0,4] [] Required := by
  refine priced 9999 [(370,p 0x64c5a8cb2620e29061482913c718838c2),(371,p 0x19316a2e990838d1c318818c2),(370,p 0x19316a2a990838d1c318818c2),(741,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step23459 : Forces 13 101 9 [1,2,0,0,7,5,6,0,0,0,8,4] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step10792 : Forces 13 101 8 [1,2,0,0,7,5,6,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step23453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23454⟩, step23455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23456⟩, step23457⟩, step23458⟩, step23459⟩, True.intro⟩
  decide +kernel

theorem step23460 : Forces 13 101 9 [1,2,0,0,0,5,6,7,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step23461 : Forces 13 101 9 [1,2,8,0,0,5,6,7,0,0,0,4] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step23462 : Forces 13 101 9 [1,2,0,8,0,5,6,7,0,0,0,4] [] Required := by
  refine priced 10002 [(833,p 0x65964a4a04a4e252622394824418820c2),(834,p 0x32caa4a5025271e314824418820c2),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step23463 : Forces 13 101 9 [1,2,0,0,8,5,6,7,0,0,0,4] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step23464 : Forces 13 101 9 [1,2,0,0,0,5,6,7,8,0,0,4] [] Required := by
  refine priced 100 [(3,p 0x659314918a40c51c628c5513c718838c2),(1,p 0x1964c52452903cd24418820c2),(7,p 0xcb262923cd24418820c2),(1,p 0xcae52923c91c318818c2)] ?_
  decide +kernel

theorem step52446 : Forces 13 101 10 [1,2,0,0,0,5,6,7,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step52447 : Forces 13 101 10 [1,2,9,0,0,5,6,7,0,8,0,4] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step52448 : Forces 13 101 10 [1,2,0,9,0,5,6,7,0,8,0,4] [] Required := by
  refine priced 13 [(1,p 0x3262d464a4a0524e25262239482c418820c2),(1,p 0x19316a2a4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step52449 : Forces 13 101 10 [1,2,0,0,9,5,6,7,0,8,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step52450 : Forces 13 101 10 [1,2,0,0,0,5,6,7,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step52451 : Forces 13 101 10 [1,2,0,0,0,5,6,7,0,8,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step23465 : Forces 13 101 9 [1,2,0,0,0,5,6,7,0,8,0,4] [] Required := by
  refine splitGap ?_ step52446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52447⟩, step52448⟩, step52449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52450⟩, True.intro⟩, step52451⟩, True.intro⟩
  decide +kernel

theorem step52452 : Forces 13 101 10 [1,2,0,0,0,5,6,7,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step52453 : Forces 13 101 10 [1,2,9,0,0,5,6,7,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52454 : Forces 13 101 10 [1,2,0,9,0,5,6,7,0,0,8,4] [] Required := by
  refine priced 10002 [(556,p 0x195ca4a04a4e252622394824418820c2),(555,p 0x195ca4a04a4e252622314824418820c2),(556,p 0xcaa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step52455 : Forces 13 101 10 [1,2,0,0,9,5,6,7,0,0,8,4] [] Required := by
  refine priced 10007 [(385,p 0x1964c4a0624e2d2614929344718838c2),(128,p 0x657292812938d1c318818c2),(1154,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step52456 : Forces 13 101 10 [1,2,0,0,0,5,6,7,9,0,8,4] [] Required := by
  refine priced 10002 [(833,p 0xc98a48a520528e44d24418820c2),(834,p 0x32529244d24418820c2)] ?_
  decide +kernel

theorem step103439 : Forces 13 101 11 [1,2,0,0,0,5,6,7,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step103440 : Forces 13 101 11 [1,2,10,0,0,5,6,7,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step404586 : Forces 13 101 15 [1,2,0,10,0,5,6,7,0,9,8,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step404587 : Forces 13 101 15 [1,2,14,10,0,5,6,7,0,9,8,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step432492 : Forces 13 101 16 [1,2,0,10,14,5,6,7,0,9,8,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432493 : Forces 13 101 16 [1,2,15,10,14,5,6,7,0,9,8,4] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step432494 : Forces 13 101 16 [1,2,0,10,14,5,6,7,15,9,8,4] [] Required := by
  refine collision 4 8 8 11 32 ?_
  decide +kernel

theorem step404588 : Forces 13 101 15 [1,2,0,10,14,5,6,7,0,9,8,4] [] Required := by
  refine splitGap ?_ step432492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404589 : Forces 13 101 15 [1,2,0,10,0,5,6,7,14,9,8,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step350430 : Forces 13 101 14 [1,2,0,10,0,5,6,7,0,9,8,4] [] Required := by
  refine splitGap ?_ step404586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404587⟩, True.intro⟩, step404588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256821 : Forces 13 101 13 [1,2,0,10,0,5,6,7,0,9,8,4] [] Required := by
  refine advance 6 8 ?_ step350430
  decide +kernel

theorem step169257 : Forces 13 101 12 [1,2,0,10,0,5,6,7,0,9,8,4] [] Required := by
  refine advance 10 12 ?_ step256821
  decide +kernel

theorem step103441 : Forces 13 101 11 [1,2,0,10,0,5,6,7,0,9,8,4] [] Required := by
  refine advance 5 7 ?_ step169257
  decide +kernel

theorem step103442 : Forces 13 101 11 [1,2,0,0,10,5,6,7,0,9,8,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step103443 : Forces 13 101 11 [1,2,0,0,0,5,6,7,10,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step52457 : Forces 13 101 10 [1,2,0,0,0,5,6,7,0,9,8,4] [] Required := by
  refine splitGap ?_ step103439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103440⟩, step103441⟩, step103442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23466 : Forces 13 101 9 [1,2,0,0,0,5,6,7,0,0,8,4] [] Required := by
  refine splitGap ?_ step52452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52453⟩, step52454⟩, step52455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52456⟩, step52457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10793 : Forces 13 101 8 [1,2,0,0,0,5,6,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step23460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23461⟩, step23462⟩, step23463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23464⟩, step23465⟩, step23466⟩, True.intro⟩
  decide +kernel

theorem step23467 : Forces 13 101 9 [1,2,0,0,0,5,6,0,7,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step23468 : Forces 13 101 9 [1,2,8,0,0,5,6,0,7,0,0,4] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step23469 : Forces 13 101 9 [1,2,0,8,0,5,6,0,7,0,0,4] [] Required := by
  refine priced 10002 [(476,p 0x65931492a520e25062239482c518828c2),(476,p 0x65931492a4a0e25061e394824418820c2),(477,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step52458 : Forces 13 101 10 [1,2,0,0,8,5,6,0,7,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step52459 : Forces 13 101 10 [1,2,9,0,8,5,6,0,7,0,0,4] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step52460 : Forces 13 101 10 [1,2,0,9,8,5,6,0,7,0,0,4] [] Required := by
  refine priced 4998 [(93,p 0x32c98a499310718830b41452083c718838c2),(35,p 0x32c98a49525071283094144a083c718838c2),(513,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step52461 : Forces 13 101 10 [1,2,0,0,8,5,6,9,7,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step52462 : Forces 13 101 10 [1,2,0,0,8,5,6,0,7,9,0,4] [] Required := by
  refine priced 10003 [(513,p 0x3262d4316932620e2d061482913c718838c2),(513,p 0x19316a10840b1c318818c2),(256,p 0x192d6a1084091c318818c2)] ?_
  decide +kernel

theorem step52463 : Forces 13 101 10 [1,2,0,0,8,5,6,0,7,0,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step23470 : Forces 13 101 9 [1,2,0,0,8,5,6,0,7,0,0,4] [] Required := by
  refine splitGap ?_ step52458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52459⟩, step52460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52461⟩, True.intro⟩, step52462⟩, step52463⟩, True.intro⟩
  decide +kernel

theorem step23471 : Forces 13 101 9 [1,2,0,0,0,5,6,8,7,0,0,4] [] Required := by
  refine priced 100 [(3,p 0x659314918a40c51c628c5513c718838c2),(1,p 0x1964c52452903cd24418820c2),(7,p 0xcb262923cd24418820c2),(1,p 0xcae52923c91c318818c2)] ?_
  decide +kernel

theorem step52464 : Forces 13 101 10 [1,2,0,0,0,5,6,0,7,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step52465 : Forces 13 101 10 [1,2,9,0,0,5,6,0,7,8,0,4] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step52466 : Forces 13 101 10 [1,2,0,9,0,5,6,0,7,8,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step103444 : Forces 13 101 11 [1,2,0,0,9,5,6,0,7,8,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step103445 : Forces 13 101 11 [1,2,10,0,9,5,6,0,7,8,0,4] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step103446 : Forces 13 101 11 [1,2,0,10,9,5,6,0,7,8,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step103447 : Forces 13 101 11 [1,2,0,0,9,5,6,10,7,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step103448 : Forces 13 101 11 [1,2,0,0,9,5,6,0,7,8,10,4] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step52467 : Forces 13 101 10 [1,2,0,0,9,5,6,0,7,8,0,4] [] Required := by
  refine splitGap ?_ step103444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103445⟩, step103446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103447⟩, True.intro⟩, True.intro⟩, step103448⟩, True.intro⟩
  decide +kernel

theorem step52468 : Forces 13 101 10 [1,2,0,0,0,5,6,9,7,8,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step52469 : Forces 13 101 10 [1,2,0,0,0,5,6,0,7,8,9,4] [] Required := by
  refine priced 10000 [(667,p 0x54941c420c3cf24418820c2),(666,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cb1c318818c2)] ?_
  decide +kernel

theorem step23472 : Forces 13 101 9 [1,2,0,0,0,5,6,0,7,8,0,4] [] Required := by
  refine splitGap ?_ step52464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52465⟩, step52466⟩, step52467⟩, True.intro⟩, True.intro⟩, step52468⟩, True.intro⟩, True.intro⟩, step52469⟩, True.intro⟩
  decide +kernel

theorem step52470 : Forces 13 101 10 [1,2,0,0,0,5,6,0,7,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step52471 : Forces 13 101 10 [1,2,9,0,0,5,6,0,7,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52472 : Forces 13 101 10 [1,2,0,9,0,5,6,0,7,0,8,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step103449 : Forces 13 101 11 [1,2,0,0,9,5,6,0,7,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step103450 : Forces 13 101 11 [1,2,10,0,9,5,6,0,7,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103451 : Forces 13 101 11 [1,2,0,10,9,5,6,0,7,0,8,4] [] Required := by
  refine priced 10005 [(667,p 0xc98a4992d0714830941442083c718838c2),(2000,p 0x5294)] ?_
  decide +kernel

theorem step103452 : Forces 13 101 11 [1,2,0,0,9,5,6,10,7,0,8,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step350431 : Forces 13 101 14 [1,2,0,0,9,5,6,0,7,10,8,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step350432 : Forces 13 101 14 [1,2,13,0,9,5,6,0,7,10,8,4] [] Required := by
  refine priced 2 [(1,p 0x44841c2108)] ?_
  decide +kernel

theorem step350433 : Forces 13 101 14 [1,2,0,13,9,5,6,0,7,10,8,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step350434 : Forces 13 101 14 [1,2,0,0,9,5,6,13,7,10,8,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step256822 : Forces 13 101 13 [1,2,0,0,9,5,6,0,7,10,8,4] [] Required := by
  refine splitGap ?_ step350431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350432⟩, step350433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169258 : Forces 13 101 12 [1,2,0,0,9,5,6,0,7,10,8,4] [] Required := by
  refine advance 10 12 ?_ step256822
  decide +kernel

theorem step103453 : Forces 13 101 11 [1,2,0,0,9,5,6,0,7,10,8,4] [] Required := by
  refine advance 5 7 ?_ step169258
  decide +kernel

theorem step52473 : Forces 13 101 10 [1,2,0,0,9,5,6,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step103449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103450⟩, step103451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103452⟩, True.intro⟩, step103453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52474 : Forces 13 101 10 [1,2,0,0,0,5,6,9,7,0,8,4] [] Required := by
  refine priced 10002 [(833,p 0xc98a48a520528e44d24418820c2),(834,p 0x32529244d24418820c2)] ?_
  decide +kernel

theorem step103454 : Forces 13 101 11 [1,2,0,0,0,5,6,0,7,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step103455 : Forces 13 101 11 [1,2,10,0,0,5,6,0,7,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103456 : Forces 13 101 11 [1,2,0,10,0,5,6,0,7,9,8,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step103457 : Forces 13 101 11 [1,2,0,0,10,5,6,0,7,9,8,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step103458 : Forces 13 101 11 [1,2,0,0,0,5,6,10,7,9,8,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step52475 : Forces 13 101 10 [1,2,0,0,0,5,6,0,7,9,8,4] [] Required := by
  refine splitGap ?_ step103454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103455⟩, step103456⟩, step103457⟩, True.intro⟩, True.intro⟩, step103458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23473 : Forces 13 101 9 [1,2,0,0,0,5,6,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step52470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52471⟩, step52472⟩, step52473⟩, True.intro⟩, True.intro⟩, step52474⟩, True.intro⟩, step52475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10794 : Forces 13 101 8 [1,2,0,0,0,5,6,0,7,0,0,4] [] Required := by
  refine splitGap ?_ step23467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23468⟩, step23469⟩, step23470⟩, True.intro⟩, True.intro⟩, step23471⟩, True.intro⟩, step23472⟩, step23473⟩, True.intro⟩
  decide +kernel

theorem step23474 : Forces 13 101 9 [1,2,0,0,0,5,6,0,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step23475 : Forces 13 101 9 [1,2,8,0,0,5,6,0,0,7,0,4] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step52476 : Forces 13 101 10 [1,2,0,8,0,5,6,0,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step52477 : Forces 13 101 10 [1,2,9,8,0,5,6,0,0,7,0,4] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step52478 : Forces 13 101 10 [1,2,0,8,9,5,6,0,0,7,0,4] [] Required := by
  refine priced 10002 [(139,p 0x3262d46592d07148309414420834618830c2),(417,p 0x3262d46572907128308414420834618830c2),(555,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step103459 : Forces 13 101 11 [1,2,0,8,0,5,6,9,0,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step103460 : Forces 13 101 11 [1,2,10,8,0,5,6,9,0,7,0,4] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step103461 : Forces 13 101 11 [1,2,0,8,10,5,6,9,0,7,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step103462 : Forces 13 101 11 [1,2,0,8,0,5,6,9,10,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step256823 : Forces 13 101 13 [1,2,0,8,0,5,6,9,0,7,10,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step256824 : Forces 13 101 13 [1,2,12,8,0,5,6,9,0,7,10,4] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step256825 : Forces 13 101 13 [1,2,0,8,12,5,6,9,0,7,10,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step256826 : Forces 13 101 13 [1,2,0,8,0,5,6,9,12,7,10,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step169259 : Forces 13 101 12 [1,2,0,8,0,5,6,9,0,7,10,4] [] Required := by
  refine splitGap ?_ step256823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256824⟩, True.intro⟩, step256825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103463 : Forces 13 101 11 [1,2,0,8,0,5,6,9,0,7,10,4] [] Required := by
  refine advance 5 7 ?_ step169259
  decide +kernel

theorem step52479 : Forces 13 101 10 [1,2,0,8,0,5,6,9,0,7,0,4] [] Required := by
  refine splitGap ?_ step103459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103460⟩, True.intro⟩, step103461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103462⟩, True.intro⟩, step103463⟩, True.intro⟩
  decide +kernel

theorem step52480 : Forces 13 101 10 [1,2,0,8,0,5,6,0,9,7,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step103464 : Forces 13 101 11 [1,2,0,8,0,5,6,0,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step103465 : Forces 13 101 11 [1,2,10,8,0,5,6,0,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103466 : Forces 13 101 11 [1,2,0,8,10,5,6,0,0,7,9,4] [] Required := by
  refine priced 9997 [(370,p 0x6592d0714830941442083c718838c2),(371,p 0x32a928388418420a24418820c2),(370,p 0x194c941c420c24418820c2)] ?_
  decide +kernel

theorem step103467 : Forces 13 101 11 [1,2,0,8,0,5,6,10,0,7,9,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step103468 : Forces 13 101 11 [1,2,0,8,0,5,6,0,10,7,9,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52481 : Forces 13 101 10 [1,2,0,8,0,5,6,0,0,7,9,4] [] Required := by
  refine splitGap ?_ step103464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103465⟩, True.intro⟩, step103466⟩, True.intro⟩, True.intro⟩, step103467⟩, step103468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23476 : Forces 13 101 9 [1,2,0,8,0,5,6,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step52476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52477⟩, True.intro⟩, step52478⟩, True.intro⟩, True.intro⟩, step52479⟩, step52480⟩, True.intro⟩, step52481⟩, True.intro⟩
  decide +kernel

theorem step23477 : Forces 13 101 9 [1,2,0,0,8,5,6,0,0,7,0,4] [] Required := by
  refine priced 9999 [(370,p 0x64c5a8cb2620e29061482913c718838c2),(371,p 0x19316a2e990838d1c318818c2),(370,p 0x19316a2a990838d1c318818c2),(741,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step52482 : Forces 13 101 10 [1,2,0,0,0,5,6,8,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step52483 : Forces 13 101 10 [1,2,9,0,0,5,6,8,0,7,0,4] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step52484 : Forces 13 101 10 [1,2,0,9,0,5,6,8,0,7,0,4] [] Required := by
  refine priced 10002 [(833,p 0x3262d45ca4a04a4e252622394824418820c2),(834,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step52485 : Forces 13 101 10 [1,2,0,0,9,5,6,8,0,7,0,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step52486 : Forces 13 101 10 [1,2,0,0,0,5,6,8,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step103469 : Forces 13 101 11 [1,2,0,0,0,5,6,8,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step103470 : Forces 13 101 11 [1,2,10,0,0,5,6,8,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step256827 : Forces 13 101 13 [1,2,0,10,0,5,6,8,0,7,9,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step256828 : Forces 13 101 13 [1,2,12,10,0,5,6,8,0,7,9,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step256829 : Forces 13 101 13 [1,2,0,10,12,5,6,8,0,7,9,4] [] Required := by
  refine priced 3 [(1,p 0x2a4a501c318818c2)] ?_
  decide +kernel

theorem step256830 : Forces 13 101 13 [1,2,0,10,0,5,6,8,12,7,9,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step169260 : Forces 13 101 12 [1,2,0,10,0,5,6,8,0,7,9,4] [] Required := by
  refine splitGap ?_ step256827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256828⟩, True.intro⟩, step256829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103471 : Forces 13 101 11 [1,2,0,10,0,5,6,8,0,7,9,4] [] Required := by
  refine advance 5 7 ?_ step169260
  decide +kernel

theorem step103472 : Forces 13 101 11 [1,2,0,0,10,5,6,8,0,7,9,4] [] Required := by
  refine priced 10001 [(1667,p 0xb92940b1c318818c2),(1666,p 0x12948b1c318818c2),(1667,p 0x94a42108)] ?_
  decide +kernel

theorem step103473 : Forces 13 101 11 [1,2,0,0,0,5,6,8,10,7,9,4] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step52487 : Forces 13 101 10 [1,2,0,0,0,5,6,8,0,7,9,4] [] Required := by
  refine splitGap ?_ step103469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103470⟩, step103471⟩, step103472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23478 : Forces 13 101 9 [1,2,0,0,0,5,6,8,0,7,0,4] [] Required := by
  refine splitGap ?_ step52482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52483⟩, step52484⟩, step52485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52486⟩, True.intro⟩, step52487⟩, True.intro⟩
  decide +kernel

theorem step52488 : Forces 13 101 10 [1,2,0,0,0,5,6,0,8,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step52489 : Forces 13 101 10 [1,2,9,0,0,5,6,0,8,7,0,4] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step52490 : Forces 13 101 10 [1,2,0,9,0,5,6,0,8,7,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52491 : Forces 13 101 10 [1,2,0,0,9,5,6,0,8,7,0,4] [] Required := by
  refine priced 10003 [(290,p 0x3262d4316932620e2d061482913c718838c2),(435,p 0x19316a18b495250710830f24418820c2),(145,p 0xc98b50b5a4990838b1c318818c2),(869,p 0x64c5a8890838b1c318818c2)] ?_
  decide +kernel

theorem step52492 : Forces 13 101 10 [1,2,0,0,0,5,6,9,8,7,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step52493 : Forces 13 101 10 [1,2,0,0,0,5,6,0,8,7,9,4] [] Required := by
  refine priced 10000 [(667,p 0x54941c420c3cf24418820c2),(666,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cb1c318818c2)] ?_
  decide +kernel

theorem step23479 : Forces 13 101 9 [1,2,0,0,0,5,6,0,8,7,0,4] [] Required := by
  refine splitGap ?_ step52488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52489⟩, step52490⟩, step52491⟩, True.intro⟩, True.intro⟩, step52492⟩, True.intro⟩, True.intro⟩, step52493⟩, True.intro⟩
  decide +kernel

theorem step52494 : Forces 13 101 10 [1,2,0,0,0,5,6,0,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step52495 : Forces 13 101 10 [1,2,9,0,0,5,6,0,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step103474 : Forces 13 101 11 [1,2,0,9,0,5,6,0,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step103475 : Forces 13 101 11 [1,2,10,9,0,5,6,0,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103476 : Forces 13 101 11 [1,2,0,9,10,5,6,0,0,7,8,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step350435 : Forces 13 101 14 [1,2,0,9,0,5,6,10,0,7,8,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350436 : Forces 13 101 14 [1,2,13,9,0,5,6,10,0,7,8,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step404590 : Forces 13 101 15 [1,2,0,9,13,5,6,10,0,7,8,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404591 : Forces 13 101 15 [1,2,14,9,13,5,6,10,0,7,8,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step404592 : Forces 13 101 15 [1,2,0,9,13,5,6,10,14,7,8,4] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step350437 : Forces 13 101 14 [1,2,0,9,13,5,6,10,0,7,8,4] [] Required := by
  refine splitGap ?_ step404590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350438 : Forces 13 101 14 [1,2,0,9,0,5,6,10,13,7,8,4] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step256831 : Forces 13 101 13 [1,2,0,9,0,5,6,10,0,7,8,4] [] Required := by
  refine splitGap ?_ step350435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350436⟩, True.intro⟩, step350437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169261 : Forces 13 101 12 [1,2,0,9,0,5,6,10,0,7,8,4] [] Required := by
  refine advance 10 12 ?_ step256831
  decide +kernel

theorem step103477 : Forces 13 101 11 [1,2,0,9,0,5,6,10,0,7,8,4] [] Required := by
  refine advance 5 7 ?_ step169261
  decide +kernel

theorem step103478 : Forces 13 101 11 [1,2,0,9,0,5,6,0,10,7,8,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52496 : Forces 13 101 10 [1,2,0,9,0,5,6,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step103474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103475⟩, True.intro⟩, step103476⟩, True.intro⟩, True.intro⟩, step103477⟩, step103478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52497 : Forces 13 101 10 [1,2,0,0,9,5,6,0,0,7,8,4] [] Required := by
  refine priced 9 [(1,p 0x5d3210710830d1c318818c2),(1,p 0x2a990838d1c318818c2),(1,p 0x2a890838d1c318818c2)] ?_
  decide +kernel

theorem step52498 : Forces 13 101 10 [1,2,0,0,0,5,6,9,0,7,8,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step52499 : Forces 13 101 10 [1,2,0,0,0,5,6,0,9,7,8,4] [] Required := by
  refine priced 10000 [(667,p 0x54941c420c3cf24418820c2),(666,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cb1c318818c2)] ?_
  decide +kernel

theorem step23480 : Forces 13 101 9 [1,2,0,0,0,5,6,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step52494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52495⟩, step52496⟩, step52497⟩, True.intro⟩, True.intro⟩, step52498⟩, step52499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10795 : Forces 13 101 8 [1,2,0,0,0,5,6,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step23474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23475⟩, step23476⟩, step23477⟩, True.intro⟩, True.intro⟩, step23478⟩, step23479⟩, True.intro⟩, step23480⟩, True.intro⟩
  decide +kernel

theorem step10796 : Forces 13 101 8 [1,2,0,0,0,5,6,0,0,0,7,4] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step4315 : Forces 13 101 7 [1,2,0,0,0,5,6,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step10789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10790⟩, step10791⟩, step10792⟩, True.intro⟩, True.intro⟩, step10793⟩, step10794⟩, step10795⟩, step10796⟩, True.intro⟩
  decide +kernel

theorem step10797 : Forces 13 101 8 [1,2,0,0,0,5,0,6,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
