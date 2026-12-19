import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24293 : Forces 13 101 9 [1,2,0,0,6,0,7,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step24294 : Forces 13 101 9 [1,2,8,0,6,0,7,0,0,5,0,4] [] Required := by
  refine priced 20 [(2,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142908),(1,p 0x3262d455121071e318a)] ?_
  decide +kernel

theorem step24295 : Forces 13 101 9 [1,2,0,8,6,0,7,0,0,5,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8cae520e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step54456 : Forces 13 101 10 [1,2,0,0,6,8,7,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step54457 : Forces 13 101 10 [1,2,9,0,6,8,7,0,0,5,0,4] [] Required := by
  refine priced 5000 [(330,p 0x3262d4655290712830841478a41852082902),(236,p 0xc98b5154c841c58841842082102),(283,p 0xc98b5154c841c2108),(236,p 0xc98b51544841c2108)] ?_
  decide +kernel

theorem step54458 : Forces 13 101 10 [1,2,0,9,6,8,7,0,0,5,0,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step54459 : Forces 13 101 10 [1,2,0,0,6,8,7,9,0,5,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step54460 : Forces 13 101 10 [1,2,0,0,6,8,7,0,9,5,0,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step54461 : Forces 13 101 10 [1,2,0,0,6,8,7,0,0,5,9,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step24296 : Forces 13 101 9 [1,2,0,0,6,8,7,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step54456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54457⟩, step54458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54459⟩, step54460⟩, True.intro⟩, step54461⟩, True.intro⟩
  decide +kernel

theorem step54462 : Forces 13 101 10 [1,2,0,0,6,0,7,8,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step54463 : Forces 13 101 10 [1,2,9,0,6,0,7,8,0,5,0,4] [] Required := by
  refine priced 10000 [(1017,p 0x3262d464a4a0524e44831468a41852082902),(339,p 0x19316a2a4a503c63142108),(508,p 0x64b5a84a523c63142108),(339,p 0xc96b5094a4318c)] ?_
  decide +kernel

theorem step54464 : Forces 13 101 10 [1,2,0,9,6,0,7,8,0,5,0,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step54465 : Forces 13 101 10 [1,2,0,0,6,9,7,8,0,5,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step54466 : Forces 13 101 10 [1,2,0,0,6,0,7,8,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step105448 : Forces 13 101 11 [1,2,0,0,6,0,7,8,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step105449 : Forces 13 101 11 [1,2,10,0,6,0,7,8,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step170997 : Forces 13 101 12 [1,2,0,10,6,0,7,8,0,5,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170998 : Forces 13 101 12 [1,2,11,10,6,0,7,8,0,5,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step170999 : Forces 13 101 12 [1,2,0,10,6,11,7,8,0,5,9,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step171000 : Forces 13 101 12 [1,2,0,10,6,0,7,8,11,5,9,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step105450 : Forces 13 101 11 [1,2,0,10,6,0,7,8,0,5,9,4] [] Required := by
  refine splitGap ?_ step170997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170998⟩, True.intro⟩, True.intro⟩, step170999⟩, True.intro⟩, True.intro⟩, step171000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171001 : Forces 13 101 12 [1,2,0,0,6,10,7,8,0,5,9,4] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step171002 : Forces 13 101 12 [1,2,11,0,6,10,7,8,0,5,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step171003 : Forces 13 101 12 [1,2,0,11,6,10,7,8,0,5,9,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step171004 : Forces 13 101 12 [1,2,0,0,6,10,7,8,11,5,9,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step105451 : Forces 13 101 11 [1,2,0,0,6,10,7,8,0,5,9,4] [] Required := by
  refine splitGap ?_ step171001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171002⟩, step171003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105452 : Forces 13 101 11 [1,2,0,0,6,0,7,8,10,5,9,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step54467 : Forces 13 101 10 [1,2,0,0,6,0,7,8,0,5,9,4] [] Required := by
  refine splitGap ?_ step105448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105449⟩, step105450⟩, True.intro⟩, step105451⟩, True.intro⟩, True.intro⟩, step105452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24297 : Forces 13 101 9 [1,2,0,0,6,0,7,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step54462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54463⟩, step54464⟩, True.intro⟩, step54465⟩, True.intro⟩, True.intro⟩, step54466⟩, True.intro⟩, step54467⟩, True.intro⟩
  decide +kernel

theorem step54468 : Forces 13 101 10 [1,2,0,0,6,0,7,0,8,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step54469 : Forces 13 101 10 [1,2,9,0,6,0,7,0,8,5,0,4] [] Required := by
  refine priced 10002 [(357,p 0x3262d431692a520e4c831468a41852082902),(357,p 0x3262d431692a520e44731468a41852082902),(715,p 0x3262d431692a4a0e44731458841842082102),(1428,p 0xb5ac318c)] ?_
  decide +kernel

theorem step54470 : Forces 13 101 10 [1,2,0,9,6,0,7,0,8,5,0,4] [] Required := by
  refine priced 9999 [(833,p 0x3262d431692e520e4c831439882c518828c2),(278,p 0x3262d431692a4a0e44731439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step105453 : Forces 13 101 11 [1,2,0,0,6,9,7,0,8,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step105454 : Forces 13 101 11 [1,2,10,0,6,9,7,0,8,5,0,4] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step105455 : Forces 13 101 11 [1,2,0,10,6,9,7,0,8,5,0,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step105456 : Forces 13 101 11 [1,2,0,0,6,9,7,10,8,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step105457 : Forces 13 101 11 [1,2,0,0,6,9,7,0,8,5,10,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step54471 : Forces 13 101 10 [1,2,0,0,6,9,7,0,8,5,0,4] [] Required := by
  refine splitGap ?_ step105453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105454⟩, step105455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105456⟩, True.intro⟩, True.intro⟩, step105457⟩, True.intro⟩
  decide +kernel

theorem step54472 : Forces 13 101 10 [1,2,0,0,6,0,7,9,8,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step54473 : Forces 13 101 10 [1,2,0,0,6,0,7,0,8,5,9,4] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step24298 : Forces 13 101 9 [1,2,0,0,6,0,7,0,8,5,0,4] [] Required := by
  refine splitGap ?_ step54468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54469⟩, step54470⟩, True.intro⟩, step54471⟩, True.intro⟩, step54472⟩, True.intro⟩, True.intro⟩, step54473⟩, True.intro⟩
  decide +kernel

theorem step54474 : Forces 13 101 10 [1,2,0,0,6,0,7,0,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step54475 : Forces 13 101 10 [1,2,9,0,6,0,7,0,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step105458 : Forces 13 101 11 [1,2,0,9,6,0,7,0,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105459 : Forces 13 101 11 [1,2,10,9,6,0,7,0,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105460 : Forces 13 101 11 [1,2,0,9,6,10,7,0,0,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step105461 : Forces 13 101 11 [1,2,0,9,6,0,7,10,0,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step105462 : Forces 13 101 11 [1,2,0,9,6,0,7,0,10,5,8,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step54476 : Forces 13 101 10 [1,2,0,9,6,0,7,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step105458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105459⟩, True.intro⟩, True.intro⟩, step105460⟩, True.intro⟩, step105461⟩, step105462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105463 : Forces 13 101 11 [1,2,0,0,6,9,7,0,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e250610828f2c518828c2),(1,p 0x653250710830d24418820c2),(1,p 0x26990838b1c318818c2)] ?_
  decide +kernel

theorem step105464 : Forces 13 101 11 [1,2,10,0,6,9,7,0,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105465 : Forces 13 101 11 [1,2,0,10,6,9,7,0,0,5,8,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step105466 : Forces 13 101 11 [1,2,0,0,6,9,7,10,0,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step105467 : Forces 13 101 11 [1,2,0,0,6,9,7,0,10,5,8,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step54477 : Forces 13 101 10 [1,2,0,0,6,9,7,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step105463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105464⟩, step105465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105466⟩, step105467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105468 : Forces 13 101 11 [1,2,0,0,6,0,7,9,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step105469 : Forces 13 101 11 [1,2,10,0,6,0,7,9,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105470 : Forces 13 101 11 [1,2,0,10,6,0,7,9,0,5,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step105471 : Forces 13 101 11 [1,2,0,0,6,10,7,9,0,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step105472 : Forces 13 101 11 [1,2,0,0,6,0,7,9,10,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step54478 : Forces 13 101 10 [1,2,0,0,6,0,7,9,0,5,8,4] [] Required := by
  refine splitGap ?_ step105468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105469⟩, step105470⟩, True.intro⟩, step105471⟩, True.intro⟩, True.intro⟩, step105472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105473 : Forces 13 101 11 [1,2,0,0,6,0,7,0,9,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step105474 : Forces 13 101 11 [1,2,10,0,6,0,7,0,9,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step171005 : Forces 13 101 12 [1,2,0,10,6,0,7,0,9,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171006 : Forces 13 101 12 [1,2,11,10,6,0,7,0,9,5,8,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step171007 : Forces 13 101 12 [1,2,0,10,6,11,7,0,9,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step171008 : Forces 13 101 12 [1,2,0,10,6,0,7,11,9,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step105475 : Forces 13 101 11 [1,2,0,10,6,0,7,0,9,5,8,4] [] Required := by
  refine splitGap ?_ step171005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171006⟩, True.intro⟩, True.intro⟩, step171007⟩, True.intro⟩, step171008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105476 : Forces 13 101 11 [1,2,0,0,6,10,7,0,9,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step105477 : Forces 13 101 11 [1,2,0,0,6,0,7,10,9,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step54479 : Forces 13 101 10 [1,2,0,0,6,0,7,0,9,5,8,4] [] Required := by
  refine splitGap ?_ step105473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105474⟩, step105475⟩, True.intro⟩, step105476⟩, True.intro⟩, step105477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24299 : Forces 13 101 9 [1,2,0,0,6,0,7,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step54474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54475⟩, step54476⟩, True.intro⟩, step54477⟩, True.intro⟩, step54478⟩, step54479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11001 : Forces 13 101 8 [1,2,0,0,6,0,7,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step24293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24294⟩, step24295⟩, True.intro⟩, step24296⟩, True.intro⟩, step24297⟩, step24298⟩, True.intro⟩, step24299⟩, True.intro⟩
  decide +kernel

theorem step24300 : Forces 13 101 9 [1,2,0,0,6,0,0,7,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step24301 : Forces 13 101 9 [1,2,8,0,6,0,0,7,0,5,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c96941544831468a41852082902),(1,p 0x2d6b1e318c),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step24302 : Forces 13 101 9 [1,2,0,8,6,0,0,7,0,5,0,4] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c9894154c8314418834618830c2),(334,p 0x64c5a8c98941544831439882c518828c2),(333,p 0x64c5a8c96941544831439882c518828c2),(333,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step54480 : Forces 13 101 10 [1,2,0,0,6,8,0,7,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step105478 : Forces 13 101 11 [1,2,9,0,6,8,0,7,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step105479 : Forces 13 101 11 [1,2,9,10,6,8,0,7,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step105480 : Forces 13 101 11 [1,2,9,0,6,8,10,7,0,5,0,4] [] Required := by
  refine priced 9998 [(769,p 0x19316a326250292714930949478c41862083102),(3846,p 0x5ad6)] ?_
  decide +kernel

theorem step105481 : Forces 13 101 11 [1,2,9,0,6,8,0,7,10,5,0,4] [] Required := by
  refine priced 16 [(1,p 0x19316a18b48c5a0a92730839468c41862083102),(2,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step105482 : Forces 13 101 11 [1,2,9,0,6,8,0,7,0,5,10,4] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step54481 : Forces 13 101 10 [1,2,9,0,6,8,0,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step105478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105479⟩, True.intro⟩, True.intro⟩, step105480⟩, True.intro⟩, step105481⟩, True.intro⟩, step105482⟩, True.intro⟩
  decide +kernel

theorem step54482 : Forces 13 101 10 [1,2,0,9,6,8,0,7,0,5,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step105483 : Forces 13 101 11 [1,2,0,0,6,8,9,7,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step105484 : Forces 13 101 11 [1,2,10,0,6,8,9,7,0,5,0,4] [] Required := by
  refine priced 10001 [(769,p 0x64c5a8b94940a49c68a41852082902),(1539,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step105485 : Forces 13 101 11 [1,2,0,10,6,8,9,7,0,5,0,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step105486 : Forces 13 101 11 [1,2,0,0,6,8,9,7,10,5,0,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step105487 : Forces 13 101 11 [1,2,0,0,6,8,9,7,0,5,10,4] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step54483 : Forces 13 101 10 [1,2,0,0,6,8,9,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step105483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105484⟩, step105485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105486⟩, True.intro⟩, step105487⟩, True.intro⟩
  decide +kernel

theorem step54484 : Forces 13 101 10 [1,2,0,0,6,8,0,7,9,5,0,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step54485 : Forces 13 101 10 [1,2,0,0,6,8,0,7,0,5,9,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step24303 : Forces 13 101 9 [1,2,0,0,6,8,0,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step54480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54481⟩, step54482⟩, True.intro⟩, True.intro⟩, step54483⟩, True.intro⟩, step54484⟩, True.intro⟩, step54485⟩, True.intro⟩
  decide +kernel

theorem step54486 : Forces 13 101 10 [1,2,0,0,6,0,8,7,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step54487 : Forces 13 101 10 [1,2,9,0,6,0,8,7,0,5,0,4] [] Required := by
  refine priced 20 [(2,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x19316a2a4a503c63142108),(1,p 0x64c5a84a523c63142108)] ?_
  decide +kernel

theorem step54488 : Forces 13 101 10 [1,2,0,9,6,0,8,7,0,5,0,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step54489 : Forces 13 101 10 [1,2,0,0,6,9,8,7,0,5,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step54490 : Forces 13 101 10 [1,2,0,0,6,0,8,7,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step105488 : Forces 13 101 11 [1,2,0,0,6,0,8,7,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step105489 : Forces 13 101 11 [1,2,10,0,6,0,8,7,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step171009 : Forces 13 101 12 [1,2,0,10,6,0,8,7,0,5,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171010 : Forces 13 101 12 [1,2,11,10,6,0,8,7,0,5,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step258627 : Forces 13 101 13 [1,2,0,10,6,11,8,7,0,5,9,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step258628 : Forces 13 101 13 [1,2,12,10,6,11,8,7,0,5,9,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step258629 : Forces 13 101 13 [1,2,0,10,6,11,8,7,12,5,9,4] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step171011 : Forces 13 101 12 [1,2,0,10,6,11,8,7,0,5,9,4] [] Required := by
  refine splitGap ?_ step258627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171012 : Forces 13 101 12 [1,2,0,10,6,0,8,7,11,5,9,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step105490 : Forces 13 101 11 [1,2,0,10,6,0,8,7,0,5,9,4] [] Required := by
  refine splitGap ?_ step171009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171010⟩, True.intro⟩, True.intro⟩, step171011⟩, True.intro⟩, True.intro⟩, step171012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105491 : Forces 13 101 11 [1,2,0,0,6,10,8,7,0,5,9,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step105492 : Forces 13 101 11 [1,2,0,0,6,0,8,7,10,5,9,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step54491 : Forces 13 101 10 [1,2,0,0,6,0,8,7,0,5,9,4] [] Required := by
  refine splitGap ?_ step105488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105489⟩, step105490⟩, True.intro⟩, step105491⟩, True.intro⟩, True.intro⟩, step105492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24304 : Forces 13 101 9 [1,2,0,0,6,0,8,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step54486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54487⟩, step54488⟩, True.intro⟩, step54489⟩, True.intro⟩, True.intro⟩, step54490⟩, True.intro⟩, step54491⟩, True.intro⟩
  decide +kernel

theorem step24305 : Forces 13 101 9 [1,2,0,0,6,0,0,7,8,5,0,4] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d2316826990628f2c518828c2),(834,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step54492 : Forces 13 101 10 [1,2,0,0,6,0,0,7,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step54493 : Forces 13 101 10 [1,2,9,0,6,0,0,7,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step105493 : Forces 13 101 11 [1,2,0,9,6,0,0,7,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step105494 : Forces 13 101 11 [1,2,10,9,6,0,0,7,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step171013 : Forces 13 101 12 [1,2,0,9,6,10,0,7,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171014 : Forces 13 101 12 [1,2,11,9,6,10,0,7,0,5,8,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step404903 : Forces 13 101 15 [1,2,0,9,6,10,11,7,0,5,8,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404904 : Forces 13 101 15 [1,2,14,9,6,10,11,7,0,5,8,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404905 : Forces 13 101 15 [1,2,0,9,6,10,11,7,14,5,8,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step351109 : Forces 13 101 14 [1,2,0,9,6,10,11,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step404903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258630 : Forces 13 101 13 [1,2,0,9,6,10,11,7,0,5,8,4] [] Required := by
  refine advance 9 11 ?_ step351109
  decide +kernel

theorem step171015 : Forces 13 101 12 [1,2,0,9,6,10,11,7,0,5,8,4] [] Required := by
  refine advance 10 12 ?_ step258630
  decide +kernel

theorem step171016 : Forces 13 101 12 [1,2,0,9,6,10,0,7,11,5,8,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step105495 : Forces 13 101 11 [1,2,0,9,6,10,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step171013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171015⟩, True.intro⟩, step171016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105496 : Forces 13 101 11 [1,2,0,9,6,0,10,7,0,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step105497 : Forces 13 101 11 [1,2,0,9,6,0,0,7,10,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step54494 : Forces 13 101 10 [1,2,0,9,6,0,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step105493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105494⟩, True.intro⟩, True.intro⟩, step105495⟩, step105496⟩, True.intro⟩, step105497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105498 : Forces 13 101 11 [1,2,0,0,6,9,0,7,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step105499 : Forces 13 101 11 [1,2,10,0,6,9,0,7,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step171017 : Forces 13 101 12 [1,2,0,10,6,9,0,7,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171018 : Forces 13 101 12 [1,2,11,10,6,9,0,7,0,5,8,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step404906 : Forces 13 101 15 [1,2,0,10,6,9,11,7,0,5,8,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404907 : Forces 13 101 15 [1,2,14,10,6,9,11,7,0,5,8,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404908 : Forces 13 101 15 [1,2,0,10,6,9,11,7,14,5,8,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step351110 : Forces 13 101 14 [1,2,0,10,6,9,11,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step404906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258631 : Forces 13 101 13 [1,2,0,10,6,9,11,7,0,5,8,4] [] Required := by
  refine advance 9 11 ?_ step351110
  decide +kernel

theorem step171019 : Forces 13 101 12 [1,2,0,10,6,9,11,7,0,5,8,4] [] Required := by
  refine advance 10 12 ?_ step258631
  decide +kernel

theorem step171020 : Forces 13 101 12 [1,2,0,10,6,9,0,7,11,5,8,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step105500 : Forces 13 101 11 [1,2,0,10,6,9,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step171017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171019⟩, True.intro⟩, step171020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105501 : Forces 13 101 11 [1,2,0,0,6,9,10,7,0,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step105502 : Forces 13 101 11 [1,2,0,0,6,9,0,7,10,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step54495 : Forces 13 101 10 [1,2,0,0,6,9,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step105498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105499⟩, step105500⟩, True.intro⟩, True.intro⟩, step105501⟩, True.intro⟩, step105502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105503 : Forces 13 101 11 [1,2,0,0,6,0,9,7,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step105504 : Forces 13 101 11 [1,2,10,0,6,0,9,7,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105505 : Forces 13 101 11 [1,2,0,10,6,0,9,7,0,5,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step105506 : Forces 13 101 11 [1,2,0,0,6,10,9,7,0,5,8,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step105507 : Forces 13 101 11 [1,2,0,0,6,0,9,7,10,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step54496 : Forces 13 101 10 [1,2,0,0,6,0,9,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step105503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105504⟩, step105505⟩, True.intro⟩, step105506⟩, True.intro⟩, True.intro⟩, step105507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54497 : Forces 13 101 10 [1,2,0,0,6,0,0,7,9,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step24306 : Forces 13 101 9 [1,2,0,0,6,0,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step54492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54493⟩, step54494⟩, True.intro⟩, step54495⟩, step54496⟩, True.intro⟩, step54497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11002 : Forces 13 101 8 [1,2,0,0,6,0,0,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step24300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24301⟩, step24302⟩, True.intro⟩, step24303⟩, step24304⟩, True.intro⟩, step24305⟩, True.intro⟩, step24306⟩, True.intro⟩
  decide +kernel

theorem step24307 : Forces 13 101 9 [1,2,0,0,6,0,0,0,7,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step24308 : Forces 13 101 9 [1,2,8,0,6,0,0,0,7,5,0,4] [] Required := by
  refine priced 10001 [(741,p 0x64c5a862d265544731468a41852082902),(370,p 0x64c5a862d25513c731468a41852082902),(1852,p 0x2d6b2279a318a)] ?_
  decide +kernel

theorem step24309 : Forces 13 101 9 [1,2,0,8,6,0,0,0,7,5,0,4] [] Required := by
  refine priced 9999 [(370,p 0x64c5a862d26554c831439882c518828c2),(741,p 0x64c5a862d25d544731439882c518828c2),(370,p 0x2d6b1e318c),(1112,p 0xb5ac318c)] ?_
  decide +kernel

theorem step54498 : Forces 13 101 10 [1,2,0,0,6,8,0,0,7,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step54499 : Forces 13 101 10 [1,2,9,0,6,8,0,0,7,5,0,4] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step54500 : Forces 13 101 10 [1,2,0,9,6,8,0,0,7,5,0,4] [] Required := by
  refine priced 10002 [(667,p 0x3262d4316932a92730839439c834618830c2),(666,p 0x19316a18b49544739839ca1c318818c2),(667,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step105508 : Forces 13 101 11 [1,2,0,0,6,8,9,0,7,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step105509 : Forces 13 101 11 [1,2,10,0,6,8,9,0,7,5,0,4] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step105510 : Forces 13 101 11 [1,2,0,10,6,8,9,0,7,5,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step105511 : Forces 13 101 11 [1,2,0,0,6,8,9,10,7,5,0,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step105512 : Forces 13 101 11 [1,2,0,0,6,8,9,0,7,5,10,4] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step54501 : Forces 13 101 10 [1,2,0,0,6,8,9,0,7,5,0,4] [] Required := by
  refine splitGap ?_ step105508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105509⟩, step105510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105511⟩, True.intro⟩, True.intro⟩, step105512⟩, True.intro⟩
  decide +kernel

theorem step54502 : Forces 13 101 10 [1,2,0,0,6,8,0,9,7,5,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step54503 : Forces 13 101 10 [1,2,0,0,6,8,0,0,7,5,9,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step24310 : Forces 13 101 9 [1,2,0,0,6,8,0,0,7,5,0,4] [] Required := by
  refine splitGap ?_ step54498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54499⟩, step54500⟩, True.intro⟩, True.intro⟩, step54501⟩, step54502⟩, True.intro⟩, True.intro⟩, step54503⟩, True.intro⟩
  decide +kernel

theorem step54504 : Forces 13 101 10 [1,2,0,0,6,0,8,0,7,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step54505 : Forces 13 101 10 [1,2,9,0,6,0,8,0,7,5,0,4] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step54506 : Forces 13 101 10 [1,2,0,9,6,0,8,0,7,5,0,4] [] Required := by
  refine priced 9999 [(833,p 0x3262d431692e520e4c831439882c518828c2),(278,p 0x3262d431692a4a0e44731439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step105513 : Forces 13 101 11 [1,2,0,0,6,9,8,0,7,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step105514 : Forces 13 101 11 [1,2,10,0,6,9,8,0,7,5,0,4] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step105515 : Forces 13 101 11 [1,2,0,10,6,9,8,0,7,5,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step105516 : Forces 13 101 11 [1,2,0,0,6,9,8,10,7,5,0,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step105517 : Forces 13 101 11 [1,2,0,0,6,9,8,0,7,5,10,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step54507 : Forces 13 101 10 [1,2,0,0,6,9,8,0,7,5,0,4] [] Required := by
  refine splitGap ?_ step105513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105514⟩, step105515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105516⟩, True.intro⟩, True.intro⟩, step105517⟩, True.intro⟩
  decide +kernel

theorem step54508 : Forces 13 101 10 [1,2,0,0,6,0,8,9,7,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step54509 : Forces 13 101 10 [1,2,0,0,6,0,8,0,7,5,9,4] [] Required := by
  refine priced 10000 [(1333,p 0x54941c78e628d24418820c2),(667,p 0x54941c78e628d1c318818c2)] ?_
  decide +kernel

theorem step24311 : Forces 13 101 9 [1,2,0,0,6,0,8,0,7,5,0,4] [] Required := by
  refine splitGap ?_ step54504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54505⟩, step54506⟩, True.intro⟩, step54507⟩, True.intro⟩, step54508⟩, True.intro⟩, True.intro⟩, step54509⟩, True.intro⟩
  decide +kernel

theorem step24312 : Forces 13 101 9 [1,2,0,0,6,0,0,8,7,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step24313 : Forces 13 101 9 [1,2,0,0,6,0,0,0,7,5,8,4] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step11003 : Forces 13 101 8 [1,2,0,0,6,0,0,0,7,5,0,4] [] Required := by
  refine splitGap ?_ step24307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24308⟩, step24309⟩, True.intro⟩, step24310⟩, step24311⟩, step24312⟩, True.intro⟩, True.intro⟩, step24313⟩, True.intro⟩
  decide +kernel

end Pure13L101
