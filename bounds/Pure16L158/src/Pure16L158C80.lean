import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7415 : Forces 16 158 12 [1,3,0,10,0,0,6,0,8,0,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41caa6394834618830c2),(4,p 0x3efb662925ca41c9a2394834518828c2),(4,p 0x3ecae5a9254941c89e294824418820c2),(2,p 0xcae529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step7416 : Forces 16 158 12 [1,3,11,10,0,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step7417 : Forces 16 158 12 [1,3,0,10,11,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(65,p 0x1f7df3d49325a0e5ca31449883c718838c2),(81,p 0x1f7db31492e5a0e4c8314398834518828c2),(566,p 0x1f7db31492e520e4c8314398834518828c2),(81,p 0x1f7d92d492e520e4c831439882c518828c2),(178,p 0x1f6572d492a520e44731439882c518828c2),(32,p 0x1f6572d492a520e44731431882c418820c2)] ?_
  decide +kernel

theorem step7418 : Forces 16 158 12 [1,3,0,10,0,11,6,0,8,0,0,0,9,5,2] [] Required := by
  refine priced 9996 [(128,p 0x1f7df3d49325a0e2d062a49483c718838c2),(128,p 0x1f7df3d492e5a0e2d062641483c718838c2),(641,p 0x1f6d72d492a4a0e21061e314824418820c2),(385,p 0x1f6572d49264a0e21061e314824418820c2),(385,p 0x2e5294)] ?_
  decide +kernel

theorem step7419 : Forces 16 158 12 [1,3,0,10,0,0,6,11,8,0,0,0,9,5,2] [] Required := by
  refine priced 10000 [(185,p 0x1f7db314916a40b51caa641482c518828c2),(556,p 0x1f7d92d4916a40b51c9a239482c518828c2),(555,p 0xfb2b96a48a52089e294824418820c2)] ?_
  decide +kernel

theorem step12992 : Forces 16 158 13 [1,3,0,10,0,0,6,0,8,11,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41caa6394834618830c2),(4,p 0x1f7cd5a862d25ca41c9a2394834518828c2),(4,p 0x1f64b5a85ad254941c89e294824418820c2),(2,p 0x325ad621081a294a1c318818c2)] ?_
  decide +kernel

theorem step12993 : Forces 16 158 13 [1,3,12,10,0,0,6,0,8,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step12994 : Forces 16 158 13 [1,3,0,10,12,0,6,0,8,11,0,0,9,5,2] [] Required := by
  refine priced 61 [(1,p 0xfbe7ad43d6932620e5ca31449883c718838c2),(1,p 0xfbe6ad431692e5a0e4c8314398834518828c2),(1,p 0xfbe6ad431692e520e4c831439882c518828c2),(3,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step12995 : Forces 16 158 13 [1,3,0,10,0,12,6,0,8,11,0,0,9,5,2] [] Required := by
  refine priced 42 [(1,p 0xfbe7ad43d692e5a0e2d062641483c718838c2),(1,p 0xfbe6ad431692e520e25061e39482c518828c2),(3,p 0xfb25ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step12996 : Forces 16 158 13 [1,3,0,10,0,0,6,12,8,11,0,0,9,5,2] [] Required := by
  refine priced 9996 [(370,p 0xfbe72d4316916b40b59caa641482c518828c2),(1111,p 0x3ec96b50b5a489e294824418820c2),(741,p 0xb5ac294a)] ?_
  decide +kernel

theorem step17862 : Forces 16 158 14 [1,3,0,10,0,0,6,0,8,11,12,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41caa6394834618830c2),(4,p 0xf9ec58d62863125ca41c9a2394834518828c2),(4,p 0x3e631654941c89e294824418820c2),(2,p 0x631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step17863 : Forces 16 158 14 [1,3,13,10,0,0,6,0,8,11,12,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17864 : Forces 16 158 14 [1,3,0,10,13,0,6,0,8,11,12,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step17865 : Forces 16 158 14 [1,3,0,10,0,13,6,0,8,11,12,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step17866 : Forces 16 158 14 [1,3,0,10,0,0,6,13,8,11,12,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step17867 : Forces 16 158 14 [1,3,0,10,0,0,6,0,8,11,12,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x5cb41caa6394834618830c2),(4,p 0x5ca41c9a2394834518828c2),(4,p 0x54941c89e294824418820c2),(2,p 0x21081a294a1c318818c2)] ?_
  decide +kernel

theorem step12997 : Forces 16 158 13 [1,3,0,10,0,0,6,0,8,11,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step17862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17863⟩, True.intro⟩, step17864⟩, step17865⟩, True.intro⟩, step17866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12998 : Forces 16 158 13 [1,3,0,10,0,0,6,0,8,11,0,12,9,5,2] [] Required := by
  refine priced 10004 [(143,p 0x7cf5a862d25cb41caa6394834618830c2),(286,p 0x7cd5a862d254a41c99e39482c518828c2),(571,p 0x6cc5a85ad254a41c89e39482c418820c2),(286,p 0x6cc5a85ad254941c89e314824418820c2)] ?_
  decide +kernel

theorem step7420 : Forces 16 158 12 [1,3,0,10,0,0,6,0,8,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step12992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12993⟩, True.intro⟩, step12994⟩, step12995⟩, True.intro⟩, step12996⟩, True.intro⟩, True.intro⟩, step12997⟩, step12998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12999 : Forces 16 158 13 [1,3,0,10,0,0,6,0,8,0,11,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41caa6394834618830c2),(4,p 0x1f3d8b3662925ca41c9a2394834518828c2),(4,p 0x1f318b2e5a9254941c89e294824418820c2),(2,p 0xc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step13000 : Forces 16 158 13 [1,3,12,10,0,0,6,0,8,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step13001 : Forces 16 158 13 [1,3,0,10,12,0,6,0,8,0,11,0,9,5,2] [] Required := by
  refine priced 10004 [(192,p 0xf9ec59f35492e5a0e54931441883c718838c2),(193,p 0xf9ec59b31492e5a0e4c8314398834518828c2),(577,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step17868 : Forces 16 158 14 [1,3,0,10,0,12,6,0,8,0,11,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step17869 : Forces 16 158 14 [1,3,13,10,0,12,6,0,8,0,11,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17870 : Forces 16 158 14 [1,3,0,10,13,12,6,0,8,0,11,0,9,5,2] [] Required := by
  refine priced 10003 [(115,p 0x7cf62cf98a4972d0714830941442083c718838c2),(115,p 0x3e7b167cc524b96838a4184a0a34618830c2),(115,p 0x3e7b166cc524b96838a4184a0a34618830c2),(517,p 0x3e7b166cc524b948389418420a34518828c2),(58,p 0x18c6172d49264a0e24418820c2)] ?_
  decide +kernel

theorem step17871 : Forces 16 158 14 [1,3,0,10,0,12,6,13,8,0,11,0,9,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step22274 : Forces 16 158 16 [1,3,0,10,0,12,6,0,8,13,11,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step22275 : Forces 16 158 16 [1,3,15,10,0,12,6,0,8,13,11,0,9,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step22276 : Forces 16 158 16 [1,3,0,10,15,12,6,0,8,13,11,0,9,5,2] [] Required := by
  refine priced 10003 [(370,p 0x3e7b163d8a1ac4972d0714830941442083c718838c2),(371,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2)] ?_
  decide +kernel

theorem step22277 : Forces 16 158 16 [1,3,0,10,0,12,6,15,8,13,11,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step22278 : Forces 16 158 16 [1,3,0,10,0,12,6,0,8,13,11,15,9,5,2] [] Required := by
  refine collision 9 11 11 13 24 ?_
  decide +kernel

theorem step20188 : Forces 16 158 15 [1,3,0,10,0,12,6,0,8,13,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step22274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22275⟩, True.intro⟩, step22276⟩, True.intro⟩, True.intro⟩, step22277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17872 : Forces 16 158 14 [1,3,0,10,0,12,6,0,8,13,11,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step20188
  decide +kernel

theorem step17873 : Forces 16 158 14 [1,3,0,10,0,12,6,0,8,0,11,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step13002 : Forces 16 158 13 [1,3,0,10,0,12,6,0,8,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step17868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17869⟩, True.intro⟩, step17870⟩, True.intro⟩, True.intro⟩, step17871⟩, True.intro⟩, step17872⟩, True.intro⟩, step17873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13003 : Forces 16 158 13 [1,3,0,10,0,0,6,12,8,0,11,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0xf9ec5992d4916a40b51c9a239482c518828c2),(417,p 0x7cc62cb96a48a52089e294824418820c2)] ?_
  decide +kernel

theorem step17874 : Forces 16 158 14 [1,3,0,10,0,0,6,0,8,12,11,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41caa6394834618830c2),(4,p 0xf9ec58d62863125ca41c9a2394834518828c2),(4,p 0x3e631654941c89e294824418820c2),(2,p 0x631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step17875 : Forces 16 158 14 [1,3,13,10,0,0,6,0,8,12,11,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17876 : Forces 16 158 14 [1,3,0,10,13,0,6,0,8,12,11,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step22279 : Forces 16 158 16 [1,3,0,10,0,13,6,0,8,12,11,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step22280 : Forces 16 158 16 [1,3,15,10,0,13,6,0,8,12,11,0,9,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step22281 : Forces 16 158 16 [1,3,0,10,15,13,6,0,8,12,11,0,9,5,2] [] Required := by
  refine priced 10003 [(370,p 0x3e7b163d8a1ac4972d0714830941442083c718838c2),(371,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2)] ?_
  decide +kernel

theorem step22282 : Forces 16 158 16 [1,3,0,10,0,13,6,15,8,12,11,0,9,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step22283 : Forces 16 158 16 [1,3,0,10,0,13,6,0,8,12,11,15,9,5,2] [] Required := by
  refine collision 8 11 11 15 31 ?_
  decide +kernel

theorem step20189 : Forces 16 158 15 [1,3,0,10,0,13,6,0,8,12,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step22279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22280⟩, True.intro⟩, step22281⟩, True.intro⟩, True.intro⟩, step22282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17877 : Forces 16 158 14 [1,3,0,10,0,13,6,0,8,12,11,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step20189
  decide +kernel

theorem step17878 : Forces 16 158 14 [1,3,0,10,0,0,6,13,8,12,11,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x1f3d8b1ac50c6249a2394834518828c2),(1,p 0xf9ec58c6289a239482c518828c2),(1,p 0x7cc62c89e294824418820c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step17879 : Forces 16 158 14 [1,3,0,10,0,0,6,0,8,12,11,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x5cb41caa6394834618830c2),(4,p 0x5ca41c9a2394834518828c2),(4,p 0x54941c89e294824418820c2),(2,p 0x21081a294a1c318818c2)] ?_
  decide +kernel

theorem step13004 : Forces 16 158 13 [1,3,0,10,0,0,6,0,8,12,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step17874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17875⟩, True.intro⟩, step17876⟩, step17877⟩, True.intro⟩, step17878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13005 : Forces 16 158 13 [1,3,0,10,0,0,6,0,8,0,11,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41caa6394834618830c2),(4,p 0x3662925ca41c9a2394834518828c2),(4,p 0x2e5a9254941c89e294824418820c2),(2,p 0x529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step7421 : Forces 16 158 12 [1,3,0,10,0,0,6,0,8,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step12999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13000⟩, True.intro⟩, step13001⟩, step13002⟩, True.intro⟩, step13003⟩, True.intro⟩, step13004⟩, True.intro⟩, step13005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7422 : Forces 16 158 12 [1,3,0,10,0,0,6,0,8,0,0,11,9,5,2] [] Required := by
  refine priced 10000 [(769,p 0xfb662925ca41c9a2394834518828c2),(385,p 0xcae5a9254941c89e294824418820c2)] ?_
  decide +kernel

theorem step3347 : Forces 16 158 11 [1,3,0,10,0,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step7415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7416⟩, True.intro⟩, step7417⟩, step7418⟩, True.intro⟩, step7419⟩, True.intro⟩, step7420⟩, step7421⟩, step7422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7423 : Forces 16 158 12 [1,3,0,0,10,0,6,0,8,0,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41ca92628f34618830c2),(4,p 0x3efb662925ca41c990628f34518828c2),(4,p 0x3ecae5a9254941c88e628b24418820c2),(2,p 0xcae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step7424 : Forces 16 158 12 [1,3,11,0,10,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step7425 : Forces 16 158 12 [1,3,0,11,10,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(65,p 0x1f7df3d49325a0e5ca31449883c718838c2),(81,p 0x1f7db31492e5a0e4c8314398834518828c2),(566,p 0x1f7db31492e520e4c8314398834518828c2),(81,p 0x1f7d92d492e520e4c831439882c518828c2),(178,p 0x1f6572d492a520e44731439882c518828c2),(32,p 0x1f6572d492a520e44731431882c418820c2)] ?_
  decide +kernel

theorem step7426 : Forces 16 158 12 [1,3,0,0,10,11,6,0,8,0,0,0,9,5,2] [] Required := by
  refine priced 10003 [(247,p 0x1f7df3d49325a0e2d061482933c718838c2),(25,p 0x1f7df3d49325a0e29061482913c718838c2),(419,p 0x1f7d92d492a520e250610828f2c518828c2),(223,p 0x7d95ca524992838b1c318818c2),(493,p 0x195d529491084091c318818c2)] ?_
  decide +kernel

theorem step7427 : Forces 16 158 12 [1,3,0,0,10,0,6,11,8,0,0,0,9,5,2] [] Required := by
  refine priced 9998 [(94,p 0x1f7db314916a40b51ca92629134618830c2),(95,p 0x1f7db314916a40b51c992628f34518828c2),(377,p 0x1f7db314916a40b51c992628f2c518828c2),(94,p 0x1f7d92d4916a40a51c990628f2c518828c2),(566,p 0xfb2b96a48a52088e628b24418820c2),(95,p 0x657294a0c63091c318818c2)] ?_
  decide +kernel

theorem step13006 : Forces 16 158 13 [1,3,0,0,10,0,6,0,8,11,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step13007 : Forces 16 158 13 [1,3,12,0,10,0,6,0,8,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step13008 : Forces 16 158 13 [1,3,0,12,10,0,6,0,8,11,0,0,9,5,2] [] Required := by
  refine priced 10002 [(60,p 0xfbe7ad43d69325a0e54a31449883c718838c2),(479,p 0xfbe6ad431692e520e4c8314398834518828c2),(180,p 0xfbe62d42d692e520e4c831439882c518828c2),(299,p 0xfb662d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step13009 : Forces 16 158 13 [1,3,0,0,10,12,6,0,8,11,0,0,9,5,2] [] Required := by
  refine priced 9997 [(256,p 0xfbe7ad43d692e5a0e29061482913c718838c2),(342,p 0xfbe7ad431692e5a0e290612828f34618830c2),(86,p 0x1f64b5a8990838b1c318818c2),(427,p 0x6cb5ac990838b1c318818c2),(171,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step13010 : Forces 16 158 13 [1,3,0,0,10,0,6,12,8,11,0,0,9,5,2] [] Required := by
  refine priced 10001 [(139,p 0xfbe7ad4356918b40b59ca94629134618830c2),(417,p 0x7df356a18b48b5a0990628f2c518828c2),(138,p 0x7db316a16b48b5a0890628d2c518828c2),(139,p 0x3ed98b50b5a4890628d2c518828c2),(695,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step17880 : Forces 16 158 14 [1,3,0,0,10,0,6,0,8,11,12,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17881 : Forces 16 158 14 [1,3,13,0,10,0,6,0,8,11,12,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17882 : Forces 16 158 14 [1,3,0,13,10,0,6,0,8,11,12,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step17883 : Forces 16 158 14 [1,3,0,0,10,13,6,0,8,11,12,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step17884 : Forces 16 158 14 [1,3,0,0,10,0,6,13,8,11,12,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step17885 : Forces 16 158 14 [1,3,0,0,10,0,6,0,8,11,12,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x5cb41ca92628f34618830c2),(4,p 0x5ca41c990628f34518828c2),(4,p 0x54941c88e628b24418820c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step13011 : Forces 16 158 13 [1,3,0,0,10,0,6,0,8,11,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step17880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17881⟩, step17882⟩, True.intro⟩, step17883⟩, True.intro⟩, step17884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13012 : Forces 16 158 13 [1,3,0,0,10,0,6,0,8,11,0,12,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(834,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step7428 : Forces 16 158 12 [1,3,0,0,10,0,6,0,8,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13007⟩, step13008⟩, True.intro⟩, step13009⟩, True.intro⟩, step13010⟩, True.intro⟩, True.intro⟩, step13011⟩, step13012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13013 : Forces 16 158 13 [1,3,0,0,10,0,6,0,8,0,11,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step13014 : Forces 16 158 13 [1,3,12,0,10,0,6,0,8,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step13015 : Forces 16 158 13 [1,3,0,12,10,0,6,0,8,0,11,0,9,5,2] [] Required := by
  refine priced 10004 [(192,p 0xf9ec59f35492e5a0e54931441883c718838c2),(193,p 0xf9ec59b31492e5a0e4c8314398834518828c2),(577,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step17886 : Forces 16 158 14 [1,3,0,0,10,12,6,0,8,0,11,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step17887 : Forces 16 158 14 [1,3,13,0,10,12,6,0,8,0,11,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17888 : Forces 16 158 14 [1,3,0,13,10,12,6,0,8,0,11,0,9,5,2] [] Required := by
  refine priced 10003 [(115,p 0x7cf62cf98a4972d0714830941442083c718838c2),(115,p 0x3e7b167cc524b96838a4184a0a34618830c2),(115,p 0x3e7b166cc524b96838a4184a0a34618830c2),(517,p 0x3e7b166cc524b948389418420a34518828c2),(58,p 0x18c6172d49264a0e24418820c2)] ?_
  decide +kernel

theorem step17889 : Forces 16 158 14 [1,3,0,0,10,12,6,13,8,0,11,0,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e7b167cc5245a902d4714a30f34618830c2),(4,p 0x1f3d8b3662922d4814a38f34518828c2),(4,p 0xf98c5972d4914a40b24418820c2),(2,p 0x318c14a5091c318818c2)] ?_
  decide +kernel

theorem step17890 : Forces 16 158 14 [1,3,0,0,10,12,6,0,8,13,11,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x7cf62c7b1431892e5a0e290612828f34618830c2),(370,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step17891 : Forces 16 158 14 [1,3,0,0,10,12,6,0,8,0,11,13,9,5,2] [] Required := by
  refine collision 4 6 11 13 22 ?_
  decide +kernel

theorem step13016 : Forces 16 158 13 [1,3,0,0,10,12,6,0,8,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step17886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17887⟩, step17888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17889⟩, True.intro⟩, step17890⟩, True.intro⟩, step17891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13017 : Forces 16 158 13 [1,3,0,0,10,0,6,12,8,0,11,0,9,5,2] [] Required := by
  refine priced 10005 [(163,p 0xf9ec59f354916a40b51c992628f2c518828c2),(406,p 0xf9ec5992d4916a40b51c992628f2c518828c2),(244,p 0xf9ec5992d4916a40a51c990628f2c518828c2),(163,p 0xf9ec5992d4916a40a51c990628d2c518828c2),(203,p 0x63185ca52478c628b1c318818c2),(203,p 0x18c60a528318c1c318818c2)] ?_
  decide +kernel

theorem step17892 : Forces 16 158 14 [1,3,0,0,10,0,6,0,8,12,11,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17893 : Forces 16 158 14 [1,3,13,0,10,0,6,0,8,12,11,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17894 : Forces 16 158 14 [1,3,0,13,10,0,6,0,8,12,11,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step17895 : Forces 16 158 14 [1,3,0,0,10,13,6,0,8,12,11,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step17896 : Forces 16 158 14 [1,3,0,0,10,0,6,13,8,12,11,0,9,5,2] [] Required := by
  refine priced 10001 [(426,p 0x1f3d8b1ac50c624992628f34518828c2),(425,p 0x1f3d8b1ac50c624990628f2c518828c2),(426,p 0xc63078c628b1c318818c2),(212,p 0x318c0c63091c318818c2)] ?_
  decide +kernel

theorem step17897 : Forces 16 158 14 [1,3,0,0,10,0,6,0,8,12,11,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x5cb41ca92628f34618830c2),(4,p 0x5ca41c990628f34518828c2),(4,p 0x54941c88e628b24418820c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step13018 : Forces 16 158 13 [1,3,0,0,10,0,6,0,8,12,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step17892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17893⟩, step17894⟩, True.intro⟩, step17895⟩, True.intro⟩, step17896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13019 : Forces 16 158 13 [1,3,0,0,10,0,6,0,8,0,11,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step7429 : Forces 16 158 12 [1,3,0,0,10,0,6,0,8,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step13013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13014⟩, step13015⟩, True.intro⟩, step13016⟩, True.intro⟩, step13017⟩, True.intro⟩, step13018⟩, True.intro⟩, step13019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7430 : Forces 16 158 12 [1,3,0,0,10,0,6,0,8,0,0,11,9,5,2] [] Required := by
  refine priced 10003 [(824,p 0xfb6629254a41c990628f2c518828c2),(235,p 0xcae5a9254941c88e628b24418820c2),(117,p 0xcae52924c841c78e628b24318818c2),(118,p 0xcae52924c841c78e62891c318818c2),(118,p 0xbaa529244841c78e62891c318818c2)] ?_
  decide +kernel

theorem step3348 : Forces 16 158 11 [1,3,0,0,10,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step7423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7424⟩, step7425⟩, True.intro⟩, step7426⟩, True.intro⟩, step7427⟩, True.intro⟩, step7428⟩, step7429⟩, step7430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3349 : Forces 16 158 11 [1,3,0,0,0,10,6,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 5 7 12 15 16 ?_
  decide +kernel

theorem step3350 : Forces 16 158 11 [1,3,0,0,0,0,6,10,8,0,0,0,9,5,2] [] Required := by
  refine collision 6 8 12 15 16 ?_
  decide +kernel

theorem step7431 : Forces 16 158 12 [1,3,0,0,0,0,6,0,8,10,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4b9683954cf34618830c2),(4,p 0x3ef9ab50c5a4b94839344f34518828c2),(4,p 0x3ec96b50b5a4a9283913cb24418820c2),(2,p 0x192d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step7432 : Forces 16 158 12 [1,3,11,0,0,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step13020 : Forces 16 158 13 [1,3,0,11,0,0,6,0,8,10,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41caa6394834618830c2),(4,p 0x1f7cd5a862d25ca41c9a2394834518828c2),(4,p 0x1f64b5a85ad254941c89e294824418820c2),(2,p 0x325ad621081a294a1c318818c2)] ?_
  decide +kernel

theorem step13021 : Forces 16 158 13 [1,3,12,11,0,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step13022 : Forces 16 158 13 [1,3,0,11,12,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine priced 10003 [(100,p 0xfbe7ad43d69325a0e5ca31449883c718838c2),(67,p 0xfbe7ad439692e5a0e54931441883c718838c2),(300,p 0xfbe6ad431692e520e4c831439882c518828c2),(266,p 0xfba62d42d692e520e4c731439882c518828c2),(267,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step13023 : Forces 16 158 13 [1,3,0,11,0,12,6,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step13024 : Forces 16 158 13 [1,3,0,11,0,0,6,12,8,10,0,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step17898 : Forces 16 158 14 [1,3,0,11,0,0,6,0,8,10,12,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41caa6394834618830c2),(4,p 0xf9ec58d62863125ca41c9a2394834518828c2),(4,p 0x3e631654941c89e294824418820c2),(2,p 0x631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step17899 : Forces 16 158 14 [1,3,13,11,0,0,6,0,8,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17900 : Forces 16 158 14 [1,3,0,11,13,0,6,0,8,10,12,0,9,5,2] [] Required := by
  refine priced 9996 [(51,p 0x7cf62c7b143d89325a0e5ca31449883c718838c2),(154,p 0x7cf62c7b143d892e5a0e54931441883c718838c2),(513,p 0x3e7b16318a2e520e4c731439882c518828c2),(256,p 0x3e7316318a2e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step22284 : Forces 16 158 16 [1,3,0,11,0,13,6,0,8,10,12,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step22285 : Forces 16 158 16 [1,3,15,11,0,13,6,0,8,10,12,0,9,5,2] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step22286 : Forces 16 158 16 [1,3,0,11,15,13,6,0,8,10,12,0,9,5,2] [] Required := by
  refine priced 10000 [(339,p 0x3e7b163d8a1ec4992d0716830a4144a083c718838c2),(339,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(508,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step22287 : Forces 16 158 16 [1,3,0,11,0,13,6,15,8,10,12,0,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step22288 : Forces 16 158 16 [1,3,0,11,0,13,6,0,8,10,12,15,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e290626394834618830c2),(4,p 0x2e520e250622394834518828c2),(4,p 0x2a4a0e21061e294824418820c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step20190 : Forces 16 158 15 [1,3,0,11,0,13,6,0,8,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step22284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22285⟩, True.intro⟩, step22286⟩, True.intro⟩, True.intro⟩, step22287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17901 : Forces 16 158 14 [1,3,0,11,0,13,6,0,8,10,12,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step20190
  decide +kernel

theorem step17902 : Forces 16 158 14 [1,3,0,11,0,0,6,13,8,10,12,0,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624aa6394834618830c2),(4,p 0x1f3d8b1ac50c6249a2394834518828c2),(4,p 0x7cc62c89e294824418820c2),(2,p 0x318c1a294a1c318818c2)] ?_
  decide +kernel

theorem step17903 : Forces 16 158 14 [1,3,0,11,0,0,6,0,8,10,12,13,9,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step13025 : Forces 16 158 13 [1,3,0,11,0,0,6,0,8,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step17898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17899⟩, True.intro⟩, step17900⟩, step17901⟩, True.intro⟩, step17902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13026 : Forces 16 158 13 [1,3,0,11,0,0,6,0,8,10,0,12,9,5,2] [] Required := by
  refine priced 10004 [(143,p 0x7cf5a862d25cb41caa6394834618830c2),(286,p 0x7cd5a862d254a41c99e39482c518828c2),(571,p 0x6cc5a85ad254a41c89e39482c418820c2),(286,p 0x6cc5a85ad254941c89e314824418820c2)] ?_
  decide +kernel

theorem step7433 : Forces 16 158 12 [1,3,0,11,0,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13021⟩, True.intro⟩, step13022⟩, step13023⟩, True.intro⟩, step13024⟩, True.intro⟩, True.intro⟩, step13025⟩, step13026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13027 : Forces 16 158 13 [1,3,0,0,11,0,6,0,8,10,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step13028 : Forces 16 158 13 [1,3,12,0,11,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step17904 : Forces 16 158 14 [1,3,0,12,11,0,6,0,8,10,0,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e549314398834618830c2),(4,p 0xfbe6ad431692e520e4c8314398834518828c2),(4,p 0x7d92d6a16b495250722398a24418820c2),(2,p 0xc96b588420318c1c318818c2)] ?_
  decide +kernel

theorem step17905 : Forces 16 158 14 [1,3,13,12,11,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step17906 : Forces 16 158 14 [1,3,0,12,11,13,6,0,8,10,0,0,9,5,2] [] Required := by
  refine priced 21 [(1,p 0x7df3d6a1eb4972d0714830a41442083c718838c2),(1,p 0x1f64b5a85ad254941c420c24418820c2)] ?_
  decide +kernel

theorem step17907 : Forces 16 158 14 [1,3,0,12,11,0,6,13,8,10,0,0,9,5,2] [] Required := by
  refine priced 17 [(1,p 0x7df396a18b48b5a05ace549314398834518828c2),(1,p 0xfb25ad42d6922398a2c418820c2)] ?_
  decide +kernel

theorem step17908 : Forces 16 158 14 [1,3,0,12,11,0,6,0,8,10,13,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step17909 : Forces 16 158 14 [1,3,0,12,11,0,6,0,8,10,0,13,9,5,2] [] Required := by
  refine priced 10003 [(526,p 0x3e6ad431692e520e4c8314398834518828c2),(527,p 0x3e62d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step13029 : Forces 16 158 13 [1,3,0,12,11,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step17904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17905⟩, True.intro⟩, True.intro⟩, step17906⟩, True.intro⟩, step17907⟩, True.intro⟩, True.intro⟩, step17908⟩, step17909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13030 : Forces 16 158 13 [1,3,0,0,11,12,6,0,8,10,0,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step13031 : Forces 16 158 13 [1,3,0,0,11,0,6,12,8,10,0,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step17910 : Forces 16 158 14 [1,3,0,0,11,0,6,0,8,10,12,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17911 : Forces 16 158 14 [1,3,13,0,11,0,6,0,8,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step22289 : Forces 16 158 16 [1,3,0,13,11,0,6,0,8,10,12,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e549314398834618830c2),(4,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(4,p 0xf98c595250722398a24418820c2),(2,p 0x18c608420318c1c318818c2)] ?_
  decide +kernel

theorem step22290 : Forces 16 158 16 [1,3,15,13,11,0,6,0,8,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step22291 : Forces 16 158 16 [1,3,0,13,11,15,6,0,8,10,12,0,9,5,2] [] Required := by
  refine priced 10000 [(339,p 0x3e7b163d8a1ec4992d0716830a4144a083c718838c2),(339,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(508,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step22292 : Forces 16 158 16 [1,3,0,13,11,0,6,15,8,10,12,0,9,5,2] [] Required := by
  refine priced 10001 [(270,p 0xf9ec58f6286312549314398834518828c2),(541,p 0xf9ec58d62863124c831439882c518828c2),(540,p 0xc630398c1c318818c2),(811,p 0x631818c6)] ?_
  decide +kernel

theorem step22293 : Forces 16 158 16 [1,3,0,13,11,0,6,0,8,10,12,15,9,5,2] [] Required := by
  refine collision 3 5 11 13 24 ?_
  decide +kernel

theorem step20191 : Forces 16 158 15 [1,3,0,13,11,0,6,0,8,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step22289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22290⟩, True.intro⟩, True.intro⟩, step22291⟩, True.intro⟩, step22292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17912 : Forces 16 158 14 [1,3,0,13,11,0,6,0,8,10,12,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step20191
  decide +kernel

theorem step17913 : Forces 16 158 14 [1,3,0,0,11,13,6,0,8,10,12,0,9,5,2] [] Required := by
  refine collision 4 7 8 11 30 ?_
  decide +kernel

theorem step17914 : Forces 16 158 14 [1,3,0,0,11,0,6,13,8,10,12,0,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624a92628f34618830c2),(4,p 0x1f3d8b1ac50c624990628f34518828c2),(4,p 0x7cc62c88e628b24418820c2),(2,p 0x318c0c63091c318818c2)] ?_
  decide +kernel

theorem step17915 : Forces 16 158 14 [1,3,0,0,11,0,6,0,8,10,12,13,9,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step13032 : Forces 16 158 13 [1,3,0,0,11,0,6,0,8,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step17910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17911⟩, step17912⟩, True.intro⟩, step17913⟩, True.intro⟩, step17914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13033 : Forces 16 158 13 [1,3,0,0,11,0,6,0,8,10,0,12,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(834,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step7434 : Forces 16 158 12 [1,3,0,0,11,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13028⟩, step13029⟩, True.intro⟩, step13030⟩, True.intro⟩, step13031⟩, True.intro⟩, True.intro⟩, step13032⟩, step13033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7435 : Forces 16 158 12 [1,3,0,0,0,11,6,0,8,10,0,0,9,5,2] [] Required := by
  refine priced 99 [(2,p 0x1f7cf5a87ad264b41c5a0c5513c718838c2),(2,p 0x1f7cf5a87ad25cb41c520c4d13c718838c2),(1,p 0x1f6cc5a85ad254941c420c3cb24418820c2),(5,p 0x1f64b5a85ad254941c420c3cb24418820c2),(1,p 0x64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step7436 : Forces 16 158 12 [1,3,0,0,0,0,6,11,8,10,0,0,9,5,2] [] Required := by
  refine priced 10004 [(267,p 0x1f7cf5a862d22d6816b3954cf3c618830c2),(400,p 0xfbe6ad4316916b41344f2c518828c2),(133,p 0x7d92d6a16b4913cb2c418820c2),(267,p 0x7d92d6a16b4913cb24418820c2),(133,p 0x32b96b50f3491c318818c2)] ?_
  decide +kernel

theorem step7437 : Forces 16 158 12 [1,3,0,0,0,0,6,0,8,10,11,0,9,5,2] [] Required := by
  refine priced 10001 [(135,p 0x1f3d8b1ec50f624b9683974d13c718838c2),(45,p 0x1f3d8b1ec50f624b9683954d13c718838c2),(586,p 0x1f3d8b1ac50c624b96839344f2c518828c2),(225,p 0xc630890838f2cb1c318818c2),(450,p 0x318c10840f2c91c318818c2)] ?_
  decide +kernel

theorem step7438 : Forces 16 158 12 [1,3,0,0,0,0,6,0,8,10,0,11,9,5,2] [] Required := by
  refine priced 9999 [(208,p 0xf9eb50d5a4b94839544f2c518828c2),(417,p 0xf9ab50c5a4a9483933cf2c518828c2),(729,p 0xc96b50b5a4a9283913cb24418820c2),(938,p 0x1a294a)] ?_
  decide +kernel

theorem step3351 : Forces 16 158 11 [1,3,0,0,0,0,6,0,8,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step7431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7432⟩, step7433⟩, step7434⟩, step7435⟩, True.intro⟩, step7436⟩, True.intro⟩, True.intro⟩, step7437⟩, step7438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
