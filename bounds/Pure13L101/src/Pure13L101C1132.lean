import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35594 : Forces 13 101 9 [1,4,0,0,3,0,7,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step75651 : Forces 13 101 10 [1,4,8,0,3,0,7,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step75652 : Forces 13 101 10 [1,4,8,9,3,0,7,0,6,0,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step75653 : Forces 13 101 10 [1,4,8,0,3,9,7,0,6,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step75654 : Forces 13 101 10 [1,4,8,0,3,0,7,9,6,0,0,2] [] Required := by
  refine priced 9996 [(345,p 0x32c98a48c520528e4c931478c41852082902),(345,p 0x32c98a48c520528e4c931468a41852082902),(344,p 0x32c98a48b520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step135588 : Forces 13 101 11 [1,4,8,0,3,0,7,0,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step135589 : Forces 13 101 11 [1,4,8,10,3,0,7,0,6,9,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step135590 : Forces 13 101 11 [1,4,8,0,3,10,7,0,6,9,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step135591 : Forces 13 101 11 [1,4,8,0,3,0,7,10,6,9,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step135592 : Forces 13 101 11 [1,4,8,0,3,0,7,0,6,9,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step75655 : Forces 13 101 10 [1,4,8,0,3,0,7,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step135588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135589⟩, True.intro⟩, step135590⟩, True.intro⟩, step135591⟩, True.intro⟩, True.intro⟩, step135592⟩, True.intro⟩
  decide +kernel

theorem step135593 : Forces 13 101 11 [1,4,8,0,3,0,7,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step135594 : Forces 13 101 11 [1,4,8,10,3,0,7,0,6,0,9,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step135595 : Forces 13 101 11 [1,4,8,0,3,10,7,0,6,0,9,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step418752 : Forces 13 101 15 [1,4,8,0,3,0,7,10,6,0,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step418753 : Forces 13 101 15 [1,4,8,14,3,0,7,10,6,0,9,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step418754 : Forces 13 101 15 [1,4,8,0,3,14,7,10,6,0,9,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step418755 : Forces 13 101 15 [1,4,8,0,3,0,7,10,6,14,9,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step377945 : Forces 13 101 14 [1,4,8,0,3,0,7,10,6,0,9,2] [] Required := by
  refine splitGap ?_ step418752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418753⟩, True.intro⟩, step418754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304898 : Forces 13 101 13 [1,4,8,0,3,0,7,10,6,0,9,2] [] Required := by
  refine advance 0 3 ?_ step377945
  decide +kernel

theorem step212266 : Forces 13 101 12 [1,4,8,0,3,0,7,10,6,0,9,2] [] Required := by
  refine advance 1 3 ?_ step304898
  decide +kernel

theorem step135596 : Forces 13 101 11 [1,4,8,0,3,0,7,10,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step212266
  decide +kernel

theorem step418756 : Forces 13 101 15 [1,4,8,0,3,0,7,0,6,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step418757 : Forces 13 101 15 [1,4,8,14,3,0,7,0,6,10,9,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step418758 : Forces 13 101 15 [1,4,8,0,3,14,7,0,6,10,9,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step418759 : Forces 13 101 15 [1,4,8,0,3,0,7,14,6,10,9,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step377946 : Forces 13 101 14 [1,4,8,0,3,0,7,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step418756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418757⟩, True.intro⟩, step418758⟩, True.intro⟩, step418759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304899 : Forces 13 101 13 [1,4,8,0,3,0,7,0,6,10,9,2] [] Required := by
  refine advance 0 3 ?_ step377946
  decide +kernel

theorem step212267 : Forces 13 101 12 [1,4,8,0,3,0,7,0,6,10,9,2] [] Required := by
  refine advance 1 3 ?_ step304899
  decide +kernel

theorem step135597 : Forces 13 101 11 [1,4,8,0,3,0,7,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step212267
  decide +kernel

theorem step75656 : Forces 13 101 10 [1,4,8,0,3,0,7,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step135593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135594⟩, True.intro⟩, step135595⟩, True.intro⟩, step135596⟩, True.intro⟩, step135597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35595 : Forces 13 101 9 [1,4,8,0,3,0,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step75651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75652⟩, True.intro⟩, step75653⟩, True.intro⟩, step75654⟩, True.intro⟩, step75655⟩, step75656⟩, True.intro⟩
  decide +kernel

theorem step75657 : Forces 13 101 10 [1,4,0,8,3,0,7,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step75658 : Forces 13 101 10 [1,4,9,8,3,0,7,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step75659 : Forces 13 101 10 [1,4,0,8,3,9,7,0,6,0,0,2] [] Required := by
  refine priced 9998 [(119,p 0x32c98a499310714830a4144a083c718838c2),(357,p 0x32c98a499290712830941442083c618830c2),(357,p 0x1964c524a948389418420a34518828c2),(1905,p 0x325294)] ?_
  decide +kernel

theorem step75660 : Forces 13 101 10 [1,4,0,8,3,0,7,9,6,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step75661 : Forces 13 101 10 [1,4,0,8,3,0,7,0,6,9,0,2] [] Required := by
  refine priced 9999 [(270,p 0x3262d4316932520e4c9314418834518828c2),(811,p 0x3262d431692a520e44831439882c518828c2),(270,p 0xc5ac318c)] ?_
  decide +kernel

theorem step75662 : Forces 13 101 10 [1,4,0,8,3,0,7,0,6,0,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step35596 : Forces 13 101 9 [1,4,0,8,3,0,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step75657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75658⟩, True.intro⟩, True.intro⟩, step75659⟩, True.intro⟩, step75660⟩, True.intro⟩, step75661⟩, step75662⟩, True.intro⟩
  decide +kernel

theorem step75663 : Forces 13 101 10 [1,4,0,0,3,8,7,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step75664 : Forces 13 101 10 [1,4,9,0,3,8,7,0,6,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x32c98a499290712830941478e41862083102),(1429,p 0x1954a5244210)] ?_
  decide +kernel

theorem step75665 : Forces 13 101 10 [1,4,0,9,3,8,7,0,6,0,0,2] [] Required := by
  refine priced 9998 [(119,p 0x32c98a499310714830a4144a083c718838c2),(357,p 0x32c98a499290712830941442083c618830c2),(357,p 0x1964c524a948389418420a34518828c2),(1905,p 0x325294)] ?_
  decide +kernel

theorem step75666 : Forces 13 101 10 [1,4,0,0,3,8,7,9,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step75667 : Forces 13 101 10 [1,4,0,0,3,8,7,0,6,9,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step75668 : Forces 13 101 10 [1,4,0,0,3,8,7,0,6,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step35597 : Forces 13 101 9 [1,4,0,0,3,8,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step75663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75664⟩, step75665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75666⟩, True.intro⟩, step75667⟩, step75668⟩, True.intro⟩
  decide +kernel

theorem step35598 : Forces 13 101 9 [1,4,0,0,3,0,7,8,6,0,0,2] [] Required := by
  refine priced 9997 [(476,p 0x659314918a40b51c992628f34518828c2),(476,p 0x659314918a40a51c992628f2c518828c2),(953,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step75669 : Forces 13 101 10 [1,4,0,0,3,0,7,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step75670 : Forces 13 101 10 [1,4,9,0,3,0,7,0,6,8,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step135598 : Forces 13 101 11 [1,4,0,9,3,0,7,0,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step135599 : Forces 13 101 11 [1,4,10,9,3,0,7,0,6,8,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step135600 : Forces 13 101 11 [1,4,0,9,3,10,7,0,6,8,0,2] [] Required := by
  refine priced 9998 [(238,p 0x19316a18b499310714830a4144a083c718838c2),(714,p 0xc98b50c5a4a948388418420a2c518828c2),(1667,p 0x62d6)] ?_
  decide +kernel

theorem step135601 : Forces 13 101 11 [1,4,0,9,3,0,7,10,6,8,0,2] [] Required := by
  refine priced 10002 [(75,p 0xc98b50c5a462d04c8314398834518828c2),(373,p 0xc98b50c5a462d04c831439882c518828c2),(74,p 0xc98b50c5a462d044831439882c518828c2),(299,p 0xc98b50c5a462d044831431882c518828c2),(75,p 0x64c5a862d244831431882c518818c2),(149,p 0x3262d43c731431881c318818c2),(373,p 0x19316a1e398a1c318818c2),(149,p 0x19316a1e318a1c318818c2),(75,p 0x3262d4)] ?_
  decide +kernel

theorem step135602 : Forces 13 101 11 [1,4,0,9,3,0,7,0,6,8,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step75671 : Forces 13 101 10 [1,4,0,9,3,0,7,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step135598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135599⟩, True.intro⟩, True.intro⟩, step135600⟩, True.intro⟩, step135601⟩, True.intro⟩, True.intro⟩, step135602⟩, True.intro⟩
  decide +kernel

theorem step135603 : Forces 13 101 11 [1,4,0,0,3,9,7,0,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step135604 : Forces 13 101 11 [1,4,10,0,3,9,7,0,6,8,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step135605 : Forces 13 101 11 [1,4,0,10,3,9,7,0,6,8,0,2] [] Required := by
  refine priced 9998 [(238,p 0x19316a18b499310714830a4144a083c718838c2),(714,p 0xc98b50c5a4a948388418420a2c518828c2),(1667,p 0x62d6)] ?_
  decide +kernel

theorem step135606 : Forces 13 101 11 [1,4,0,0,3,9,7,10,6,8,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step135607 : Forces 13 101 11 [1,4,0,0,3,9,7,0,6,8,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step75672 : Forces 13 101 10 [1,4,0,0,3,9,7,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step135603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135604⟩, step135605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135606⟩, True.intro⟩, True.intro⟩, step135607⟩, True.intro⟩
  decide +kernel

theorem step75673 : Forces 13 101 10 [1,4,0,0,3,0,7,9,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step135608 : Forces 13 101 11 [1,4,0,0,3,0,7,0,6,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step135609 : Forces 13 101 11 [1,4,10,0,3,0,7,0,6,8,9,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step304900 : Forces 13 101 13 [1,4,0,10,3,0,7,0,6,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304901 : Forces 13 101 13 [1,4,12,10,3,0,7,0,6,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step304902 : Forces 13 101 13 [1,4,0,10,3,12,7,0,6,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step304903 : Forces 13 101 13 [1,4,0,10,3,0,7,12,6,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step212268 : Forces 13 101 12 [1,4,0,10,3,0,7,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step304900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304901⟩, True.intro⟩, True.intro⟩, step304902⟩, True.intro⟩, step304903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135610 : Forces 13 101 11 [1,4,0,10,3,0,7,0,6,8,9,2] [] Required := by
  refine advance 10 12 ?_ step212268
  decide +kernel

theorem step135611 : Forces 13 101 11 [1,4,0,0,3,10,7,0,6,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step135612 : Forces 13 101 11 [1,4,0,0,3,0,7,10,6,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step75674 : Forces 13 101 10 [1,4,0,0,3,0,7,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step135608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135609⟩, step135610⟩, True.intro⟩, step135611⟩, True.intro⟩, step135612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35599 : Forces 13 101 9 [1,4,0,0,3,0,7,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step75669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75670⟩, step75671⟩, True.intro⟩, step75672⟩, True.intro⟩, step75673⟩, True.intro⟩, True.intro⟩, step75674⟩, True.intro⟩
  decide +kernel

theorem step75675 : Forces 13 101 10 [1,4,0,0,3,0,7,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212269 : Forces 13 101 12 [1,4,9,0,3,0,7,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step212270 : Forces 13 101 12 [1,4,9,11,3,0,7,0,6,0,8,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step212271 : Forces 13 101 12 [1,4,9,0,3,11,7,0,6,0,8,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step304904 : Forces 13 101 13 [1,4,9,0,3,0,7,11,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step304905 : Forces 13 101 13 [1,4,9,12,3,0,7,11,6,0,8,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step446772 : Forces 13 101 17 [1,4,9,0,3,12,7,11,6,0,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446773 : Forces 13 101 17 [1,4,9,16,3,12,7,11,6,0,8,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step446774 : Forces 13 101 17 [1,4,9,0,3,12,7,11,6,16,8,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step438702 : Forces 13 101 16 [1,4,9,0,3,12,7,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step446772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418760 : Forces 13 101 15 [1,4,9,0,3,12,7,11,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step438702
  decide +kernel

theorem step377947 : Forces 13 101 14 [1,4,9,0,3,12,7,11,6,0,8,2] [] Required := by
  refine advance 0 3 ?_ step418760
  decide +kernel

theorem step304906 : Forces 13 101 13 [1,4,9,0,3,12,7,11,6,0,8,2] [] Required := by
  refine advance 1 3 ?_ step377947
  decide +kernel

theorem step304907 : Forces 13 101 13 [1,4,9,0,3,0,7,11,6,12,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step212272 : Forces 13 101 12 [1,4,9,0,3,0,7,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step304904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304905⟩, True.intro⟩, step304906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304908 : Forces 13 101 13 [1,4,9,0,3,0,7,0,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step304909 : Forces 13 101 13 [1,4,9,12,3,0,7,0,6,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step304910 : Forces 13 101 13 [1,4,9,0,3,12,7,0,6,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step304911 : Forces 13 101 13 [1,4,9,0,3,0,7,12,6,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step212273 : Forces 13 101 12 [1,4,9,0,3,0,7,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step304908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304909⟩, True.intro⟩, step304910⟩, True.intro⟩, step304911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135613 : Forces 13 101 11 [1,4,9,0,3,0,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step212269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212270⟩, True.intro⟩, step212271⟩, True.intro⟩, step212272⟩, True.intro⟩, step212273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75676 : Forces 13 101 10 [1,4,9,0,3,0,7,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135613
  decide +kernel

theorem step212274 : Forces 13 101 12 [1,4,0,9,3,0,7,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step212275 : Forces 13 101 12 [1,4,11,9,3,0,7,0,6,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step377948 : Forces 13 101 14 [1,4,0,9,3,11,7,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step377949 : Forces 13 101 14 [1,4,13,9,3,11,7,0,6,0,8,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step377950 : Forces 13 101 14 [1,4,0,9,3,11,7,13,6,0,8,2] [] Required := by
  refine priced 10005 [(667,p 0x326292314818a38a518528a3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step377951 : Forces 13 101 14 [1,4,0,9,3,11,7,0,6,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step304912 : Forces 13 101 13 [1,4,0,9,3,11,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step377948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377950⟩, True.intro⟩, step377951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212276 : Forces 13 101 12 [1,4,0,9,3,11,7,0,6,0,8,2] [] Required := by
  refine advance 3 5 ?_ step304912
  decide +kernel

theorem step212277 : Forces 13 101 12 [1,4,0,9,3,0,7,11,6,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step377952 : Forces 13 101 14 [1,4,0,9,3,0,7,0,6,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step377953 : Forces 13 101 14 [1,4,13,9,3,0,7,0,6,11,8,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step377954 : Forces 13 101 14 [1,4,0,9,3,13,7,0,6,11,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step377955 : Forces 13 101 14 [1,4,0,9,3,0,7,13,6,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step304913 : Forces 13 101 13 [1,4,0,9,3,0,7,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step377952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377953⟩, True.intro⟩, True.intro⟩, step377954⟩, True.intro⟩, step377955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212278 : Forces 13 101 12 [1,4,0,9,3,0,7,0,6,11,8,2] [] Required := by
  refine advance 3 5 ?_ step304913
  decide +kernel

theorem step135614 : Forces 13 101 11 [1,4,0,9,3,0,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step212274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212275⟩, True.intro⟩, True.intro⟩, step212276⟩, True.intro⟩, step212277⟩, True.intro⟩, step212278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75677 : Forces 13 101 10 [1,4,0,9,3,0,7,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135614
  decide +kernel

theorem step212279 : Forces 13 101 12 [1,4,0,0,3,9,7,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step212280 : Forces 13 101 12 [1,4,11,0,3,9,7,0,6,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step377956 : Forces 13 101 14 [1,4,0,11,3,9,7,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step377957 : Forces 13 101 14 [1,4,13,11,3,9,7,0,6,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step377958 : Forces 13 101 14 [1,4,0,11,3,9,7,13,6,0,8,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step377959 : Forces 13 101 14 [1,4,0,11,3,9,7,0,6,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step304914 : Forces 13 101 13 [1,4,0,11,3,9,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step377956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377958⟩, True.intro⟩, step377959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212281 : Forces 13 101 12 [1,4,0,11,3,9,7,0,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step304914
  decide +kernel

theorem step377960 : Forces 13 101 14 [1,4,0,0,3,9,7,11,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step377961 : Forces 13 101 14 [1,4,13,0,3,9,7,11,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step377962 : Forces 13 101 14 [1,4,0,13,3,9,7,11,6,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step377963 : Forces 13 101 14 [1,4,0,0,3,9,7,11,6,13,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step304915 : Forces 13 101 13 [1,4,0,0,3,9,7,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step377960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377961⟩, step377962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212282 : Forces 13 101 12 [1,4,0,0,3,9,7,11,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step304915
  decide +kernel

theorem step212283 : Forces 13 101 12 [1,4,0,0,3,9,7,0,6,11,8,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step135615 : Forces 13 101 11 [1,4,0,0,3,9,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step212279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212280⟩, step212281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212282⟩, True.intro⟩, step212283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75678 : Forces 13 101 10 [1,4,0,0,3,9,7,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135615
  decide +kernel

theorem step212284 : Forces 13 101 12 [1,4,0,0,3,0,7,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step212285 : Forces 13 101 12 [1,4,11,0,3,0,7,9,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step212286 : Forces 13 101 12 [1,4,0,11,3,0,7,9,6,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step212287 : Forces 13 101 12 [1,4,0,0,3,11,7,9,6,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x326292314814a38f2c518828c2)] ?_
  decide +kernel

theorem step212288 : Forces 13 101 12 [1,4,0,0,3,0,7,9,6,11,8,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step135616 : Forces 13 101 11 [1,4,0,0,3,0,7,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step212284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212285⟩, step212286⟩, True.intro⟩, step212287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75679 : Forces 13 101 10 [1,4,0,0,3,0,7,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135616
  decide +kernel

theorem step212289 : Forces 13 101 12 [1,4,0,0,3,0,7,0,6,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212290 : Forces 13 101 12 [1,4,11,0,3,0,7,0,6,9,8,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step304916 : Forces 13 101 13 [1,4,0,11,3,0,7,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304917 : Forces 13 101 13 [1,4,12,11,3,0,7,0,6,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step304918 : Forces 13 101 13 [1,4,0,11,3,12,7,0,6,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step304919 : Forces 13 101 13 [1,4,0,11,3,0,7,12,6,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step212291 : Forces 13 101 12 [1,4,0,11,3,0,7,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step304916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304917⟩, True.intro⟩, True.intro⟩, step304918⟩, True.intro⟩, step304919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212292 : Forces 13 101 12 [1,4,0,0,3,11,7,0,6,9,8,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step212293 : Forces 13 101 12 [1,4,0,0,3,0,7,11,6,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step135617 : Forces 13 101 11 [1,4,0,0,3,0,7,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step212289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212290⟩, step212291⟩, True.intro⟩, step212292⟩, True.intro⟩, step212293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75680 : Forces 13 101 10 [1,4,0,0,3,0,7,0,6,9,8,2] [] Required := by
  refine advance 10 12 ?_ step135617
  decide +kernel

theorem step35600 : Forces 13 101 9 [1,4,0,0,3,0,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step75675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75676⟩, step75677⟩, True.intro⟩, step75678⟩, True.intro⟩, step75679⟩, True.intro⟩, step75680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15868 : Forces 13 101 8 [1,4,0,0,3,0,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step35594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35595⟩, step35596⟩, True.intro⟩, step35597⟩, True.intro⟩, step35598⟩, True.intro⟩, step35599⟩, step35600⟩, True.intro⟩
  decide +kernel

theorem step35601 : Forces 13 101 9 [1,4,0,0,3,0,0,7,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb26292314826990628f2c518828c2),(1,p 0x65931492688e628d24418820c2),(1,p 0x19314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step35602 : Forces 13 101 9 [1,4,8,0,3,0,0,7,6,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step35603 : Forces 13 101 9 [1,4,0,8,3,0,0,7,6,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step35604 : Forces 13 101 9 [1,4,0,0,3,8,0,7,6,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314918a41524e612728f34518828c2),(1,p 0x64a52818c6),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step35605 : Forces 13 101 9 [1,4,0,0,3,0,8,7,6,0,0,2] [] Required := by
  refine priced 9997 [(476,p 0x659314918a40b51c992628f34518828c2),(476,p 0x659314918a40a51c992628f2c518828c2),(953,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step35606 : Forces 13 101 9 [1,4,0,0,3,0,0,7,6,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2)] ?_
  decide +kernel

theorem step75681 : Forces 13 101 10 [1,4,0,0,3,0,0,7,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step75682 : Forces 13 101 10 [1,4,9,0,3,0,0,7,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step75683 : Forces 13 101 10 [1,4,0,9,3,0,0,7,6,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step212294 : Forces 13 101 12 [1,4,0,0,3,9,0,7,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step418761 : Forces 13 101 15 [1,4,11,0,3,9,0,7,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step418762 : Forces 13 101 15 [1,4,11,14,3,9,0,7,6,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step418763 : Forces 13 101 15 [1,4,11,0,3,9,14,7,6,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40a51c78c41862082902),(1667,p 0x5294)] ?_
  decide +kernel

theorem step449937 : Forces 13 101 18 [1,4,11,0,3,9,0,7,6,14,8,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step449938 : Forces 13 101 18 [1,4,11,17,3,9,0,7,6,14,8,2] [] Required := by
  refine collision 2 4 8 11 28 ?_
  decide +kernel

theorem step449939 : Forces 13 101 18 [1,4,11,0,3,9,17,7,6,14,8,2] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step446775 : Forces 13 101 17 [1,4,11,0,3,9,0,7,6,14,8,2] [] Required := by
  refine splitGap ?_ step449937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449938⟩, True.intro⟩, True.intro⟩, step449939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438703 : Forces 13 101 16 [1,4,11,0,3,9,0,7,6,14,8,2] [] Required := by
  refine advance 0 3 ?_ step446775
  decide +kernel

theorem step418764 : Forces 13 101 15 [1,4,11,0,3,9,0,7,6,14,8,2] [] Required := by
  refine advance 1 3 ?_ step438703
  decide +kernel

theorem step377964 : Forces 13 101 14 [1,4,11,0,3,9,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step418761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418762⟩, True.intro⟩, True.intro⟩, step418763⟩, True.intro⟩, True.intro⟩, step418764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304920 : Forces 13 101 13 [1,4,11,0,3,9,0,7,6,0,8,2] [] Required := by
  refine advance 7 9 ?_ step377964
  decide +kernel

theorem step212295 : Forces 13 101 12 [1,4,11,0,3,9,0,7,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step304920
  decide +kernel

theorem step212296 : Forces 13 101 12 [1,4,0,11,3,9,0,7,6,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939439c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step212297 : Forces 13 101 12 [1,4,0,0,3,9,11,7,6,0,8,2] [] Required := by
  refine priced 11 [(1,p 0x326292314814a38f34518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step418765 : Forces 13 101 15 [1,4,0,0,3,9,0,7,6,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step418766 : Forces 13 101 15 [1,4,14,0,3,9,0,7,6,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step418767 : Forces 13 101 15 [1,4,0,14,3,9,0,7,6,11,8,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step418768 : Forces 13 101 15 [1,4,0,0,3,9,14,7,6,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step377965 : Forces 13 101 14 [1,4,0,0,3,9,0,7,6,11,8,2] [] Required := by
  refine splitGap ?_ step418765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418766⟩, step418767⟩, True.intro⟩, True.intro⟩, step418768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304921 : Forces 13 101 13 [1,4,0,0,3,9,0,7,6,11,8,2] [] Required := by
  refine advance 7 9 ?_ step377965
  decide +kernel

theorem step212298 : Forces 13 101 12 [1,4,0,0,3,9,0,7,6,11,8,2] [] Required := by
  refine advance 4 6 ?_ step304921
  decide +kernel

theorem step135618 : Forces 13 101 11 [1,4,0,0,3,9,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step212294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212295⟩, step212296⟩, True.intro⟩, True.intro⟩, step212297⟩, True.intro⟩, True.intro⟩, step212298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75684 : Forces 13 101 10 [1,4,0,0,3,9,0,7,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135618
  decide +kernel

theorem step75685 : Forces 13 101 10 [1,4,0,0,3,0,9,7,6,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step75686 : Forces 13 101 10 [1,4,0,0,3,0,0,7,6,9,8,2] [] Required := by
  refine priced 10000 [(741,p 0x2a992628d2c518828c2),(370,p 0x26890628d2c518828c2),(741,p 0x318c)] ?_
  decide +kernel

theorem step35607 : Forces 13 101 9 [1,4,0,0,3,0,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step75681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75682⟩, step75683⟩, True.intro⟩, step75684⟩, step75685⟩, True.intro⟩, True.intro⟩, step75686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15869 : Forces 13 101 8 [1,4,0,0,3,0,0,7,6,0,0,2] [] Required := by
  refine splitGap ?_ step35601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35602⟩, step35603⟩, True.intro⟩, step35604⟩, step35605⟩, True.intro⟩, True.intro⟩, step35606⟩, step35607⟩, True.intro⟩
  decide +kernel

theorem step35608 : Forces 13 101 9 [1,4,0,0,3,0,0,0,6,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step35609 : Forces 13 101 9 [1,4,8,0,3,0,0,0,6,7,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step35610 : Forces 13 101 9 [1,4,0,8,3,0,0,0,6,7,0,2] [] Required := by
  refine priced 10000 [(864,p 0x64c5a862d265544831439882c518828c2),(247,p 0x64c5a862d25533c731439882c518828c2),(124,p 0x192d6a2279a318a),(617,p 0xc5ac79a318a)] ?_
  decide +kernel

theorem step75687 : Forces 13 101 10 [1,4,0,0,3,8,0,0,6,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step75688 : Forces 13 101 10 [1,4,9,0,3,8,0,0,6,7,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step75689 : Forces 13 101 10 [1,4,0,9,3,8,0,0,6,7,0,2] [] Required := by
  refine priced 10002 [(455,p 0x3262d4316932a92730939439c834618830c2),(454,p 0x3262d431692a990730739439c834518828c2),(1818,p 0x316b2239ce)] ?_
  decide +kernel

theorem step135619 : Forces 13 101 11 [1,4,0,0,3,8,9,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step135620 : Forces 13 101 11 [1,4,10,0,3,8,9,0,6,7,0,2] [] Required := by
  refine priced 20 [(1,p 0x19316a18b499290714830a41478e41862083102),(3,p 0xc98b5094202908)] ?_
  decide +kernel

theorem step135621 : Forces 13 101 11 [1,4,0,10,3,8,9,0,6,7,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step135622 : Forces 13 101 11 [1,4,0,0,3,8,9,10,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step135623 : Forces 13 101 11 [1,4,0,0,3,8,9,0,6,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step75690 : Forces 13 101 10 [1,4,0,0,3,8,9,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step135619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135620⟩, step135621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135622⟩, True.intro⟩, True.intro⟩, step135623⟩, True.intro⟩
  decide +kernel

theorem step75691 : Forces 13 101 10 [1,4,0,0,3,8,0,9,6,7,0,2] [] Required := by
  refine priced 10004 [(167,p 0x3262d4316918b41528e612728f34618830c2),(500,p 0x3262d4316918b41528e612728f34518828c2),(333,p 0x19316a18b4911ce60e728d1c318818c2),(667,p 0x19316a0e738b1c318818c2)] ?_
  decide +kernel

theorem step75692 : Forces 13 101 10 [1,4,0,0,3,8,0,0,6,7,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step35611 : Forces 13 101 9 [1,4,0,0,3,8,0,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step75687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75688⟩, step75689⟩, True.intro⟩, True.intro⟩, step75690⟩, step75691⟩, True.intro⟩, True.intro⟩, step75692⟩, True.intro⟩
  decide +kernel

theorem step75693 : Forces 13 101 10 [1,4,0,0,3,0,8,0,6,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step75694 : Forces 13 101 10 [1,4,9,0,3,0,8,0,6,7,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step135624 : Forces 13 101 11 [1,4,0,9,3,0,8,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step135625 : Forces 13 101 11 [1,4,10,9,3,0,8,0,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step135626 : Forces 13 101 11 [1,4,0,9,3,10,8,0,6,7,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step135627 : Forces 13 101 11 [1,4,0,9,3,0,8,10,6,7,0,2] [] Required := by
  refine priced 10002 [(75,p 0xc98b50c5a462d04c8314398834518828c2),(373,p 0xc98b50c5a462d04c831439882c518828c2),(74,p 0xc98b50c5a462d044831439882c518828c2),(299,p 0xc98b50c5a462d044831431882c518828c2),(75,p 0x64c5a862d244831431882c518818c2),(149,p 0x3262d43c731431881c318818c2),(373,p 0x19316a1e398a1c318818c2),(149,p 0x19316a1e318a1c318818c2),(75,p 0x3262d4)] ?_
  decide +kernel

theorem step135628 : Forces 13 101 11 [1,4,0,9,3,0,8,0,6,7,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step75695 : Forces 13 101 10 [1,4,0,9,3,0,8,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step135624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135625⟩, True.intro⟩, True.intro⟩, step135626⟩, True.intro⟩, step135627⟩, True.intro⟩, True.intro⟩, step135628⟩, True.intro⟩
  decide +kernel

theorem step135629 : Forces 13 101 11 [1,4,0,0,3,9,8,0,6,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step212299 : Forces 13 101 12 [1,4,10,0,3,9,8,0,6,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step212300 : Forces 13 101 12 [1,4,10,11,3,9,8,0,6,7,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step212301 : Forces 13 101 12 [1,4,10,0,3,9,8,11,6,7,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step212302 : Forces 13 101 12 [1,4,10,0,3,9,8,0,6,7,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step135630 : Forces 13 101 11 [1,4,10,0,3,9,8,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step212299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212301⟩, True.intro⟩, True.intro⟩, step212302⟩, True.intro⟩
  decide +kernel

theorem step135631 : Forces 13 101 11 [1,4,0,10,3,9,8,0,6,7,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step135632 : Forces 13 101 11 [1,4,0,0,3,9,8,10,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step135633 : Forces 13 101 11 [1,4,0,0,3,9,8,0,6,7,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step75696 : Forces 13 101 10 [1,4,0,0,3,9,8,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step135629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135630⟩, step135631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135632⟩, True.intro⟩, True.intro⟩, step135633⟩, True.intro⟩
  decide +kernel

theorem step75697 : Forces 13 101 10 [1,4,0,0,3,0,8,9,6,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step135634 : Forces 13 101 11 [1,4,0,0,3,0,8,0,6,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step135635 : Forces 13 101 11 [1,4,10,0,3,0,8,0,6,7,9,2] [] Required := by
  refine priced 9999 [(588,p 0x2a4a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step135636 : Forces 13 101 11 [1,4,0,10,3,0,8,0,6,7,9,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step135637 : Forces 13 101 11 [1,4,0,0,3,10,8,0,6,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step135638 : Forces 13 101 11 [1,4,0,0,3,0,8,10,6,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step75698 : Forces 13 101 10 [1,4,0,0,3,0,8,0,6,7,9,2] [] Required := by
  refine splitGap ?_ step135634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135635⟩, step135636⟩, True.intro⟩, step135637⟩, True.intro⟩, step135638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35612 : Forces 13 101 9 [1,4,0,0,3,0,8,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step75693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75694⟩, step75695⟩, True.intro⟩, step75696⟩, True.intro⟩, step75697⟩, True.intro⟩, True.intro⟩, step75698⟩, True.intro⟩
  decide +kernel

theorem step35613 : Forces 13 101 9 [1,4,0,0,3,0,0,8,6,7,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d231682a992628f2c518828c2),(834,p 0x19316a1e68c628b1c318818c2)] ?_
  decide +kernel

theorem step75699 : Forces 13 101 10 [1,4,0,0,3,0,0,0,6,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step75700 : Forces 13 101 10 [1,4,9,0,3,0,0,0,6,7,8,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step75701 : Forces 13 101 10 [1,4,0,9,3,0,0,0,6,7,8,2] [] Required := by
  refine priced 9999 [(444,p 0x65544831439882c518828c2),(667,p 0x5d344731439882c518828c2),(889,p 0x2279a318a)] ?_
  decide +kernel

theorem step75702 : Forces 13 101 10 [1,4,0,0,3,9,0,0,6,7,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x4cf1ce60e728d1c318818c2),(3334,p 0x4210)] ?_
  decide +kernel

theorem step212303 : Forces 13 101 12 [1,4,0,0,3,0,9,0,6,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212304 : Forces 13 101 12 [1,4,11,0,3,0,9,0,6,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step304922 : Forces 13 101 13 [1,4,0,11,3,0,9,0,6,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304923 : Forces 13 101 13 [1,4,12,11,3,0,9,0,6,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step304924 : Forces 13 101 13 [1,4,0,11,3,12,9,0,6,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step304925 : Forces 13 101 13 [1,4,0,11,3,0,9,12,6,7,8,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step212305 : Forces 13 101 12 [1,4,0,11,3,0,9,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step304922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304923⟩, True.intro⟩, True.intro⟩, step304924⟩, True.intro⟩, step304925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212306 : Forces 13 101 12 [1,4,0,0,3,11,9,0,6,7,8,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step212307 : Forces 13 101 12 [1,4,0,0,3,0,9,11,6,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step135639 : Forces 13 101 11 [1,4,0,0,3,0,9,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step212303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212304⟩, step212305⟩, True.intro⟩, step212306⟩, True.intro⟩, step212307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75703 : Forces 13 101 10 [1,4,0,0,3,0,9,0,6,7,8,2] [] Required := by
  refine advance 10 12 ?_ step135639
  decide +kernel

theorem step75704 : Forces 13 101 10 [1,4,0,0,3,0,0,9,6,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step35614 : Forces 13 101 9 [1,4,0,0,3,0,0,0,6,7,8,2] [] Required := by
  refine splitGap ?_ step75699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75700⟩, step75701⟩, True.intro⟩, step75702⟩, step75703⟩, step75704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15870 : Forces 13 101 8 [1,4,0,0,3,0,0,0,6,7,0,2] [] Required := by
  refine splitGap ?_ step35608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35609⟩, step35610⟩, True.intro⟩, step35611⟩, step35612⟩, step35613⟩, True.intro⟩, True.intro⟩, step35614⟩, True.intro⟩
  decide +kernel

theorem step35615 : Forces 13 101 9 [1,4,0,0,3,0,0,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
