import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46060 : Forces 13 101 9 [3,1,0,0,5,0,6,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step46061 : Forces 13 101 9 [3,1,8,0,5,0,6,0,7,0,0,2] [] Required := by
  refine priced 10002 [(156,p 0x65931492a520e4c831478a41852082902),(469,p 0x65931492a520e4c831468a41852082902),(156,p 0x65931492a4a0e4c831468a41852082902),(313,p 0x65931492a4a0e44731468a41852082902),(1250,p 0xc94a508420318c),(468,p 0x64a528318c)] ?_
  decide +kernel

theorem step46062 : Forces 13 101 9 [3,1,0,8,5,0,6,0,7,0,0,2] [] Required := by
  refine priced 10001 [(90,p 0x659314932620e54931449883c718830c2),(451,p 0x659314932520e4c831439882c518828c2),(585,p 0x65931492a4a0e44731439882c518820c2),(225,p 0x64a528318c)] ?_
  decide +kernel

theorem step94473 : Forces 13 101 10 [3,1,0,0,5,8,6,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step94474 : Forces 13 101 10 [3,1,9,0,5,8,6,0,7,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step94475 : Forces 13 101 10 [3,1,0,9,5,8,6,0,7,0,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step94476 : Forces 13 101 10 [3,1,0,0,5,8,6,9,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step158720 : Forces 13 101 11 [3,1,0,0,5,8,6,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step158721 : Forces 13 101 11 [3,1,10,0,5,8,6,0,7,9,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step158722 : Forces 13 101 11 [3,1,0,10,5,8,6,0,7,9,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step158723 : Forces 13 101 11 [3,1,0,0,5,8,6,10,7,9,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step158724 : Forces 13 101 11 [3,1,0,0,5,8,6,0,7,9,10,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step94477 : Forces 13 101 10 [3,1,0,0,5,8,6,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step158720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158721⟩, step158722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158723⟩, True.intro⟩, True.intro⟩, step158724⟩, True.intro⟩
  decide +kernel

theorem step158725 : Forces 13 101 11 [3,1,0,0,5,8,6,0,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step158726 : Forces 13 101 11 [3,1,10,0,5,8,6,0,7,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158727 : Forces 13 101 11 [3,1,0,10,5,8,6,0,7,0,9,2] [] Required := by
  refine priced 8 [(1,p 0x64c524a928389418420a2c518820c2)] ?_
  decide +kernel

theorem step158728 : Forces 13 101 11 [3,1,0,0,5,8,6,10,7,0,9,2] [] Required := by
  refine priced 10001 [(130,p 0x326292314816a39134618828c2),(779,p 0x326292314816a38f2c518828c2),(520,p 0x91c318818c2)] ?_
  decide +kernel

theorem step158729 : Forces 13 101 11 [3,1,0,0,5,8,6,0,7,10,9,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step94478 : Forces 13 101 10 [3,1,0,0,5,8,6,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step158725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158726⟩, step158727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158728⟩, True.intro⟩, step158729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46063 : Forces 13 101 9 [3,1,0,0,5,8,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step94473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94474⟩, step94475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94476⟩, True.intro⟩, step94477⟩, step94478⟩, True.intro⟩
  decide +kernel

theorem step46064 : Forces 13 101 9 [3,1,0,0,5,0,6,8,7,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step94479 : Forces 13 101 10 [3,1,0,0,5,0,6,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step242428 : Forces 13 101 12 [3,1,9,0,5,0,6,0,7,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step242429 : Forces 13 101 12 [3,1,9,11,5,0,6,0,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step242430 : Forces 13 101 12 [3,1,9,0,5,11,6,0,7,8,0,2] [] Required := by
  refine priced 10000 [(833,p 0x19316a18b495290710830841468a41852082902),(834,p 0x3262d44c841c2908),(833,p 0x18b5884202108)] ?_
  decide +kernel

theorem step242431 : Forces 13 101 12 [3,1,9,0,5,0,6,11,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step242432 : Forces 13 101 12 [3,1,9,0,5,0,6,0,7,8,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step158730 : Forces 13 101 11 [3,1,9,0,5,0,6,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step242428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step242429⟩, True.intro⟩, step242430⟩, True.intro⟩, step242431⟩, True.intro⟩, True.intro⟩, step242432⟩, True.intro⟩
  decide +kernel

theorem step94480 : Forces 13 101 10 [3,1,9,0,5,0,6,0,7,8,0,2] [] Required := by
  refine advance 1 3 ?_ step158730
  decide +kernel

theorem step94481 : Forces 13 101 10 [3,1,0,9,5,0,6,0,7,8,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316932520e4c831439882c518828c2),(444,p 0x3262d431692a4a0e44731439882c518828c2),(889,p 0xb5ac318c)] ?_
  decide +kernel

theorem step94482 : Forces 13 101 10 [3,1,0,0,5,9,6,0,7,8,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step94483 : Forces 13 101 10 [3,1,0,0,5,0,6,9,7,8,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step158731 : Forces 13 101 11 [3,1,0,0,5,0,6,0,7,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step158732 : Forces 13 101 11 [3,1,10,0,5,0,6,0,7,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158733 : Forces 13 101 11 [3,1,0,10,5,0,6,0,7,8,9,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step158734 : Forces 13 101 11 [3,1,0,0,5,10,6,0,7,8,9,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step158735 : Forces 13 101 11 [3,1,0,0,5,0,6,10,7,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step94484 : Forces 13 101 10 [3,1,0,0,5,0,6,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step158731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158732⟩, step158733⟩, True.intro⟩, step158734⟩, True.intro⟩, step158735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46065 : Forces 13 101 9 [3,1,0,0,5,0,6,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step94479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94480⟩, step94481⟩, True.intro⟩, step94482⟩, True.intro⟩, step94483⟩, True.intro⟩, True.intro⟩, step94484⟩, True.intro⟩
  decide +kernel

theorem step94485 : Forces 13 101 10 [3,1,0,0,5,0,6,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step94486 : Forces 13 101 10 [3,1,9,0,5,0,6,0,7,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step242433 : Forces 13 101 12 [3,1,0,9,5,0,6,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242434 : Forces 13 101 12 [3,1,11,9,5,0,6,0,7,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step338179 : Forces 13 101 13 [3,1,0,9,5,11,6,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338180 : Forces 13 101 13 [3,1,12,9,5,11,6,0,7,0,8,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step338181 : Forces 13 101 13 [3,1,0,9,5,11,6,12,7,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step338182 : Forces 13 101 13 [3,1,0,9,5,11,6,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step242435 : Forces 13 101 12 [3,1,0,9,5,11,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step338179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338181⟩, True.intro⟩, step338182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242436 : Forces 13 101 12 [3,1,0,9,5,0,6,11,7,0,8,2] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520528e4c831439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step338183 : Forces 13 101 13 [3,1,0,9,5,0,6,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338184 : Forces 13 101 13 [3,1,12,9,5,0,6,0,7,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step338185 : Forces 13 101 13 [3,1,0,9,5,12,6,0,7,11,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step338186 : Forces 13 101 13 [3,1,0,9,5,0,6,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step242437 : Forces 13 101 12 [3,1,0,9,5,0,6,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step338183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338184⟩, True.intro⟩, True.intro⟩, step338185⟩, True.intro⟩, step338186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158736 : Forces 13 101 11 [3,1,0,9,5,0,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step242433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242434⟩, True.intro⟩, True.intro⟩, step242435⟩, True.intro⟩, step242436⟩, True.intro⟩, step242437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94487 : Forces 13 101 10 [3,1,0,9,5,0,6,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158736
  decide +kernel

theorem step242438 : Forces 13 101 12 [3,1,0,0,5,9,6,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step242439 : Forces 13 101 12 [3,1,11,0,5,9,6,0,7,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step338187 : Forces 13 101 13 [3,1,0,11,5,9,6,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step338188 : Forces 13 101 13 [3,1,12,11,5,9,6,0,7,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step338189 : Forces 13 101 13 [3,1,0,11,5,9,6,12,7,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step338190 : Forces 13 101 13 [3,1,0,11,5,9,6,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step242440 : Forces 13 101 12 [3,1,0,11,5,9,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step338187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338189⟩, True.intro⟩, step338190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242441 : Forces 13 101 12 [3,1,0,0,5,9,6,11,7,0,8,2] [] Required := by
  refine priced 10002 [(889,p 0x3262922d4814a38f2c518828c2),(444,p 0xc94a48b1c318818c2),(223,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step338191 : Forces 13 101 13 [3,1,0,0,5,9,6,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step338192 : Forces 13 101 13 [3,1,12,0,5,9,6,0,7,11,8,2] [] Required := by
  refine priced 10001 [(1429,p 0x132107162106),(1428,p 0x4c841c2908),(1429,p 0x84202908)] ?_
  decide +kernel

theorem step338193 : Forces 13 101 13 [3,1,0,12,5,9,6,0,7,11,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step338194 : Forces 13 101 13 [3,1,0,0,5,9,6,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step242442 : Forces 13 101 12 [3,1,0,0,5,9,6,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step338191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338192⟩, step338193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158737 : Forces 13 101 11 [3,1,0,0,5,9,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step242438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242439⟩, step242440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242441⟩, True.intro⟩, step242442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94488 : Forces 13 101 10 [3,1,0,0,5,9,6,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158737
  decide +kernel

theorem step94489 : Forces 13 101 10 [3,1,0,0,5,0,6,9,7,0,8,2] [] Required := by
  refine priced 20 [(2,p 0x19314918a40a51c992628f2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step242443 : Forces 13 101 12 [3,1,0,0,5,0,6,0,7,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step242444 : Forces 13 101 12 [3,1,11,0,5,0,6,0,7,9,8,2] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step242445 : Forces 13 101 12 [3,1,0,11,5,0,6,0,7,9,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step242446 : Forces 13 101 12 [3,1,0,0,5,11,6,0,7,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step242447 : Forces 13 101 12 [3,1,0,0,5,0,6,11,7,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step158738 : Forces 13 101 11 [3,1,0,0,5,0,6,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step242443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242444⟩, step242445⟩, True.intro⟩, step242446⟩, True.intro⟩, step242447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94490 : Forces 13 101 10 [3,1,0,0,5,0,6,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step158738
  decide +kernel

theorem step46066 : Forces 13 101 9 [3,1,0,0,5,0,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step94485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94486⟩, step94487⟩, True.intro⟩, step94488⟩, True.intro⟩, step94489⟩, True.intro⟩, step94490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20256 : Forces 13 101 8 [3,1,0,0,5,0,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step46060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46061⟩, step46062⟩, True.intro⟩, step46063⟩, True.intro⟩, step46064⟩, True.intro⟩, step46065⟩, step46066⟩, True.intro⟩
  decide +kernel

theorem step46067 : Forces 13 101 9 [3,1,0,0,5,0,6,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step46068 : Forces 13 101 9 [3,1,8,0,5,0,6,0,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step94491 : Forces 13 101 10 [3,1,0,8,5,0,6,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step94492 : Forces 13 101 10 [3,1,9,8,5,0,6,0,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step94493 : Forces 13 101 10 [3,1,0,8,5,9,6,0,0,7,0,2] [] Required := by
  refine priced 33 [(1,p 0x3262d46592907148308414420834618828c2),(2,p 0x19316a32a928388418420a2c518820c2),(1,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step94494 : Forces 13 101 10 [3,1,0,8,5,0,6,9,0,7,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step94495 : Forces 13 101 10 [3,1,0,8,5,0,6,0,9,7,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316932520e4c831439882c518828c2),(444,p 0x3262d431692a4a0e44731439882c518828c2),(889,p 0xb5ac318c)] ?_
  decide +kernel

theorem step158739 : Forces 13 101 11 [3,1,0,8,5,0,6,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step158740 : Forces 13 101 11 [3,1,10,8,5,0,6,0,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158741 : Forces 13 101 11 [3,1,0,8,5,10,6,0,0,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step158742 : Forces 13 101 11 [3,1,0,8,5,0,6,10,0,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step158743 : Forces 13 101 11 [3,1,0,8,5,0,6,0,10,7,9,2] [] Required := by
  refine priced 9 [(1,p 0x2e520e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step94496 : Forces 13 101 10 [3,1,0,8,5,0,6,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step158739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158740⟩, True.intro⟩, True.intro⟩, step158741⟩, True.intro⟩, step158742⟩, step158743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46069 : Forces 13 101 9 [3,1,0,8,5,0,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step94491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94492⟩, True.intro⟩, True.intro⟩, step94493⟩, True.intro⟩, step94494⟩, step94495⟩, True.intro⟩, step94496⟩, True.intro⟩
  decide +kernel

theorem step46070 : Forces 13 101 9 [3,1,0,0,5,8,6,0,0,7,0,2] [] Required := by
  refine priced 10000 [(154,p 0x64c5a8cb2620e2d061482913c718838c2),(102,p 0x64c5a8cb2620e29061482913c718838c2),(154,p 0x64c5a8cb2620e29061482913c718830c2),(205,p 0x19316a32990838d1c318818c2),(308,p 0x19316a2a890838d1c318818c2),(821,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step94497 : Forces 13 101 10 [3,1,0,0,5,0,6,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step94498 : Forces 13 101 10 [3,1,9,0,5,0,6,8,0,7,0,2] [] Required := by
  refine priced 10000 [(1000,p 0x3262d464a4a0524e44831468a41852082902),(333,p 0x19316a2a4a503c73142908),(334,p 0x64c5a84a523c63142108),(666,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step94499 : Forces 13 101 10 [3,1,0,9,5,0,6,8,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step94500 : Forces 13 101 10 [3,1,0,0,5,9,6,8,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step94501 : Forces 13 101 10 [3,1,0,0,5,0,6,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step158744 : Forces 13 101 11 [3,1,0,0,5,0,6,8,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step158745 : Forces 13 101 11 [3,1,10,0,5,0,6,8,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step338195 : Forces 13 101 13 [3,1,0,10,5,0,6,8,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338196 : Forces 13 101 13 [3,1,12,10,5,0,6,8,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step338197 : Forces 13 101 13 [3,1,0,10,5,12,6,8,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step338198 : Forces 13 101 13 [3,1,0,10,5,0,6,8,12,7,9,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step242448 : Forces 13 101 12 [3,1,0,10,5,0,6,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step338195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338196⟩, True.intro⟩, True.intro⟩, step338197⟩, True.intro⟩, True.intro⟩, step338198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158746 : Forces 13 101 11 [3,1,0,10,5,0,6,8,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step242448
  decide +kernel

theorem step158747 : Forces 13 101 11 [3,1,0,0,5,10,6,8,0,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step158748 : Forces 13 101 11 [3,1,0,0,5,0,6,8,10,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step94502 : Forces 13 101 10 [3,1,0,0,5,0,6,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step158744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158745⟩, step158746⟩, True.intro⟩, step158747⟩, True.intro⟩, True.intro⟩, step158748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46071 : Forces 13 101 9 [3,1,0,0,5,0,6,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step94497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94498⟩, step94499⟩, True.intro⟩, step94500⟩, True.intro⟩, True.intro⟩, step94501⟩, True.intro⟩, step94502⟩, True.intro⟩
  decide +kernel

theorem step94503 : Forces 13 101 10 [3,1,0,0,5,0,6,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step94504 : Forces 13 101 10 [3,1,9,0,5,0,6,0,8,7,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d431692a520e44831468a41852082902),(238,p 0x3262d431692a520e44731468a41852082902),(119,p 0x3262d431692a520e44731458a41852082102),(238,p 0x3262d431692a4a0e44731458a41852082102),(1072,p 0x19316a26420e3c73142908)] ?_
  decide +kernel

theorem step94505 : Forces 13 101 10 [3,1,0,9,5,0,6,0,8,7,0,2] [] Required := by
  refine priced 10000 [(556,p 0x3262d431692e520e4c831439882c518828c2),(555,p 0x3262d431692a520e44831439882c518828c2),(556,p 0xc5ac318c)] ?_
  decide +kernel

theorem step94506 : Forces 13 101 10 [3,1,0,0,5,9,6,0,8,7,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step94507 : Forces 13 101 10 [3,1,0,0,5,0,6,9,8,7,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step158749 : Forces 13 101 11 [3,1,0,0,5,0,6,0,8,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step158750 : Forces 13 101 11 [3,1,10,0,5,0,6,0,8,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158751 : Forces 13 101 11 [3,1,0,10,5,0,6,0,8,7,9,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step158752 : Forces 13 101 11 [3,1,0,0,5,10,6,0,8,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step158753 : Forces 13 101 11 [3,1,0,0,5,0,6,10,8,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step94508 : Forces 13 101 10 [3,1,0,0,5,0,6,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step158749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158750⟩, step158751⟩, True.intro⟩, step158752⟩, True.intro⟩, step158753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46072 : Forces 13 101 9 [3,1,0,0,5,0,6,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step94503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94504⟩, step94505⟩, True.intro⟩, step94506⟩, True.intro⟩, step94507⟩, True.intro⟩, True.intro⟩, step94508⟩, True.intro⟩
  decide +kernel

theorem step94509 : Forces 13 101 10 [3,1,0,0,5,0,6,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step94510 : Forces 13 101 10 [3,1,9,0,5,0,6,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step242449 : Forces 13 101 12 [3,1,0,9,5,0,6,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242450 : Forces 13 101 12 [3,1,11,9,5,0,6,0,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step242451 : Forces 13 101 12 [3,1,0,9,5,11,6,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step242452 : Forces 13 101 12 [3,1,0,9,5,0,6,11,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step338199 : Forces 13 101 13 [3,1,0,9,5,0,6,0,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step338200 : Forces 13 101 13 [3,1,12,9,5,0,6,0,11,7,8,2] [] Required := by
  refine collision 2 5 8 11 26 ?_
  decide +kernel

theorem step338201 : Forces 13 101 13 [3,1,0,9,5,12,6,0,11,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step338202 : Forces 13 101 13 [3,1,0,9,5,0,6,12,11,7,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step242453 : Forces 13 101 12 [3,1,0,9,5,0,6,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step338199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338200⟩, True.intro⟩, True.intro⟩, step338201⟩, True.intro⟩, step338202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158754 : Forces 13 101 11 [3,1,0,9,5,0,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step242449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242450⟩, True.intro⟩, True.intro⟩, step242451⟩, True.intro⟩, step242452⟩, step242453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94511 : Forces 13 101 10 [3,1,0,9,5,0,6,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step158754
  decide +kernel

theorem step94512 : Forces 13 101 10 [3,1,0,0,5,9,6,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step94513 : Forces 13 101 10 [3,1,0,0,5,0,6,9,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step242454 : Forces 13 101 12 [3,1,0,0,5,0,6,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step242455 : Forces 13 101 12 [3,1,11,0,5,0,6,0,9,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step242456 : Forces 13 101 12 [3,1,0,11,5,0,6,0,9,7,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step242457 : Forces 13 101 12 [3,1,0,0,5,11,6,0,9,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step242458 : Forces 13 101 12 [3,1,0,0,5,0,6,11,9,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step158755 : Forces 13 101 11 [3,1,0,0,5,0,6,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step242454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242455⟩, step242456⟩, True.intro⟩, step242457⟩, True.intro⟩, step242458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94514 : Forces 13 101 10 [3,1,0,0,5,0,6,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step158755
  decide +kernel

theorem step46073 : Forces 13 101 9 [3,1,0,0,5,0,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step94509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94510⟩, step94511⟩, True.intro⟩, step94512⟩, True.intro⟩, step94513⟩, step94514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20257 : Forces 13 101 8 [3,1,0,0,5,0,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step46067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46068⟩, step46069⟩, True.intro⟩, step46070⟩, True.intro⟩, step46071⟩, step46072⟩, True.intro⟩, step46073⟩, True.intro⟩
  decide +kernel

end Pure13L101
