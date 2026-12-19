import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21805 : Forces 17 181 12 [1,3,0,0,0,10,6,0,9,0,0,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c30b6629264b41c520c4cf34618830c2),(4,p 0x10c30b662925cb41c520c44f34618830c2),(12,p 0x10c2eb662925ca41c4a0c44f34518828c2),(8,p 0x10b6cb25a9254941c420c3cb24418820c2),(4,p 0x6d9657294922420e3491c318818c2),(2,p 0x6d95ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step21806 : Forces 17 181 12 [1,3,11,0,0,10,6,0,9,0,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step21807 : Forces 17 181 12 [1,3,0,11,0,10,6,0,9,0,0,0,0,8,5,2] [] Required := by
  refine priced 10005 [(13,p 0x861861394932620e2d062a49483c718838c2),(189,p 0x86185b3149325a0e29062641483c718838c2),(455,p 0x8616d931492a520e25061e39482c418820c2),(63,p 0x85d6592d492a4a0e25061e314824418820c2),(568,p 0x85b6572d49264a0e21061e314824418820c2),(985,p 0xcae5294)] ?_
  decide +kernel

theorem step21808 : Forces 17 181 12 [1,3,0,0,11,10,6,0,9,0,0,0,0,8,5,2] [] Required := by
  refine priced 10000 [(259,p 0x8618613949325a0e2d061482913c718838c2),(179,p 0x86185b31492e5a0e29061282913c718838c2),(25,p 0x86185b31492e5a0e290612828f34518828c2),(203,p 0x8616d92d492a520e250610828f2c418820c2),(68,p 0x42db2b96a493250710830b1c318818c2),(80,p 0x1b6595ca52489083891c318818c2),(438,p 0x1b657294a1084091c318818c2)] ?_
  decide +kernel

theorem step21809 : Forces 17 181 12 [1,3,0,0,0,10,6,11,9,0,0,0,0,8,5,2] [] Required := by
  refine priced 10000 [(339,p 0x86185b314918a40b51c528c4cf34618830c2),(339,p 0x430bad98a48b520528e44f34518828c2),(339,p 0x216d964b52452903cb24418820c2),(169,p 0x36cae52942c91c318818c2)] ?_
  decide +kernel

theorem step21810 : Forces 17 181 12 [1,3,0,0,0,10,6,0,9,11,0,0,0,8,5,2] [] Required := by
  refine priced 73 [(1,p 0x8618505a872d264c41c5a0c5533c718838c2),(1,p 0x8618505a872d264c41c5a0c5513c718838c2),(1,p 0x8616cc5a862d254a41c4a0c44f2c518828c2),(4,p 0x85d64c5a85ad254941c420c3cd24418820c2),(3,p 0x1b64b5ac42102c91c318818c2),(1,p 0x1b64b5ac59218c6)] ?_
  decide +kernel

theorem step41873 : Forces 17 181 13 [1,3,0,0,0,10,6,0,9,0,11,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step41874 : Forces 17 181 13 [1,3,12,0,0,10,6,0,9,0,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step80009 : Forces 17 181 15 [1,3,0,12,0,10,6,0,9,0,11,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step80010 : Forces 17 181 15 [1,3,14,12,0,10,6,0,9,0,11,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step80011 : Forces 17 181 15 [1,3,0,12,14,10,6,0,9,0,11,0,0,8,5,2] [] Required := by
  refine priced 10006 [(152,p 0x2185062cd98a4992d0714830941442083c718838c2),(151,p 0x2185062cd98a4972d0714830941442083c718838c2),(152,p 0x10c283166cc524b96838a4184a0a34618830c2),(303,p 0x10c283166cc524b96838a418420a34618830c2)] ?_
  decide +kernel

theorem step80012 : Forces 17 181 15 [1,3,0,12,0,10,6,14,9,0,11,0,0,8,5,2] [] Required := by
  refine priced 10003 [(81,p 0x2185062cd98a48c5205a8e2d462649483c718838c2),(651,p 0x10c2731664c5245a9029472239482c518828c2),(488,p 0x85b318b325a9229481e294824418820c2),(406,p 0x6318)] ?_
  decide +kernel

theorem step80013 : Forces 17 181 15 [1,3,0,12,0,10,6,0,9,14,11,0,0,8,5,2] [] Required := by
  refine priced 10003 [(324,p 0x2185062c8314358932620e2d062641483c718838c2),(32,p 0x2185062c731431892e520e25061e39482c518828c2),(162,p 0x10b66316318a2a4a0e21061e314824418820c2),(485,p 0x10b66316318a264a0e21061e314824418820c2),(162,p 0x10b66316318a264a0e21061e294824418820c2),(162,p 0x6318)] ?_
  decide +kernel

theorem step153962 : Forces 17 181 18 [1,3,0,12,0,10,6,0,9,0,11,14,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step153963 : Forces 17 181 18 [1,3,17,12,0,10,6,0,9,0,11,14,0,8,5,2] [] Required := by
  refine priced 5 [(1,p 0x109ad6172d49264a0e21061e3148)] ?_
  decide +kernel

theorem step153964 : Forces 17 181 18 [1,3,0,12,17,10,6,0,9,0,11,14,0,8,5,2] [] Required := by
  refine priced 9997 [(128,p 0x10a0d6106acd98a4992d0714830941442083c718838c2),(128,p 0x10a0d6106acd98a4972d0714830941442083c718838c2),(129,p 0x8506b083566cc524b96838a4184a0a34618830c2),(384,p 0x8506b083566cc524b96838a418420a34618830c2)] ?_
  decide +kernel

theorem step153965 : Forces 17 181 18 [1,3,0,12,0,10,6,17,9,0,11,14,0,8,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10a0d6106acd98a48c5205a8e29462641483c618830c2),(967,p 0x2139ac325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step171565 : Forces 17 181 19 [1,3,0,12,0,10,6,0,9,17,11,14,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step171566 : Forces 17 181 19 [1,3,18,12,0,10,6,0,9,17,11,14,0,8,5,2] [] Required := by
  refine priced 5 [(1,p 0x2135ac264a0e21061e3148)] ?_
  decide +kernel

theorem step171567 : Forces 17 181 19 [1,3,0,12,18,10,6,0,9,17,11,14,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 28 ?_
  decide +kernel

theorem step171568 : Forces 17 181 19 [1,3,0,12,0,10,6,18,9,17,11,14,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d6106ac735435a92641483c718838c2),(3,p 0x2139ac1e314824418820c2)] ?_
  decide +kernel

theorem step171569 : Forces 17 181 19 [1,3,0,12,0,10,6,0,9,17,11,14,18,8,5,2] [] Required := by
  refine collision 8 10 12 14 26 ?_
  decide +kernel

theorem step153966 : Forces 17 181 18 [1,3,0,12,0,10,6,0,9,17,11,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step171565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171566⟩, True.intro⟩, step171567⟩, True.intro⟩, True.intro⟩, step171568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153967 : Forces 17 181 18 [1,3,0,12,0,10,6,0,9,0,11,14,17,8,5,2] [] Required := by
  refine collision 10 12 12 14 25 ?_
  decide +kernel

theorem step126537 : Forces 17 181 17 [1,3,0,12,0,10,6,0,9,0,11,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step153962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153963⟩, True.intro⟩, step153964⟩, True.intro⟩, True.intro⟩, step153965⟩, True.intro⟩, step153966⟩, True.intro⟩, True.intro⟩, step153967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100437 : Forces 17 181 16 [1,3,0,12,0,10,6,0,9,0,11,14,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step126537
  decide +kernel

theorem step80014 : Forces 17 181 15 [1,3,0,12,0,10,6,0,9,0,11,14,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100437
  decide +kernel

theorem step80015 : Forces 17 181 15 [1,3,0,12,0,10,6,0,9,0,11,0,14,8,5,2] [] Required := by
  refine priced 10003 [(93,p 0x10a0c5a13549325a0e2d062a49483c718838c2),(185,p 0x10a0c59b31492e5a0e29062641482c518828c2),(92,p 0x109cc5992d492a4a0e25061e39482c518828c2),(1019,p 0xe9ac5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step63882 : Forces 17 181 14 [1,3,0,12,0,10,6,0,9,0,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80010⟩, True.intro⟩, step80011⟩, True.intro⟩, True.intro⟩, step80012⟩, True.intro⟩, step80013⟩, True.intro⟩, step80014⟩, step80015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41875 : Forces 17 181 13 [1,3,0,12,0,10,6,0,9,0,11,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63882
  decide +kernel

theorem step41876 : Forces 17 181 13 [1,3,0,0,12,10,6,0,9,0,11,0,0,8,5,2] [] Required := by
  refine priced 10002 [(60,p 0x430a0c5a14149325a0e2d061482913c718838c2),(4,p 0x430a0c59d31492e5a0e290612828f3c618830c2),(590,p 0x430a0c59b31492e5a0e290612828f3c618830c2),(5,p 0x430a0c59b31492e520e250610828f2c518828c2),(62,p 0x216cc62cb96a493250710830b1c318818c2),(45,p 0x2164c62cb96a493250710830b1c318818c2),(61,p 0x10b263165cb524890838b1c318818c2),(276,p 0xdb263165ca52489083891c318818c2)] ?_
  decide +kernel

theorem step41877 : Forces 17 181 13 [1,3,0,0,0,10,6,12,9,0,11,0,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(1,p 0x10b6631664b52452903cb24418820c2),(1,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step41878 : Forces 17 181 13 [1,3,0,0,0,10,6,0,9,12,11,0,0,8,5,2] [] Required := by
  refine priced 51 [(1,p 0x430a0c590628731264c41c5a0c5533c718838c2),(1,p 0x430a0c5906286b1264b41c5a0c4d13c718838c2),(3,p 0x216cc62c63144c941c420c3cb24418820c2),(1,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step80016 : Forces 17 181 15 [1,3,0,0,0,10,6,0,9,0,11,12,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step80017 : Forces 17 181 15 [1,3,14,0,0,10,6,0,9,0,11,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step153968 : Forces 17 181 18 [1,3,0,14,0,10,6,0,9,0,11,12,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step153969 : Forces 17 181 18 [1,3,17,14,0,10,6,0,9,0,11,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step153970 : Forces 17 181 18 [1,3,0,14,17,10,6,0,9,0,11,12,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d6106acd98a4992d0714830941442083c718838c2),(2,p 0x8506b0735664c524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step153971 : Forces 17 181 18 [1,3,0,14,0,10,6,17,9,0,11,12,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step171570 : Forces 17 181 19 [1,3,0,14,0,10,6,0,9,17,11,12,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step176850 : Forces 17 181 20 [1,3,18,14,0,10,6,0,9,17,11,12,0,8,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d071483131ca40c51862883142),(4,p 0x42835841ab1ad5172d071483111ca40c51862883142),(12,p 0x42835839ab1ad51729071283111ca40c51852882942),(8,p 0x2135ac2a4a0e21061e2948),(4,p 0x6b5a44841c314a),(2,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step176851 : Forces 17 181 20 [1,3,18,14,19,10,6,0,9,17,11,12,0,8,5,2] [] Required := by
  refine collision 3 7 8 12 49 ?_
  decide +kernel

theorem step176852 : Forces 17 181 20 [1,3,18,14,0,10,6,19,9,17,11,12,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 28 ?_
  decide +kernel

theorem step176853 : Forces 17 181 20 [1,3,18,14,0,10,6,0,9,17,11,12,19,8,5,2] [] Required := by
  refine collision 2 4 12 15 32 ?_
  decide +kernel

theorem step171571 : Forces 17 181 19 [1,3,18,14,0,10,6,0,9,17,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step176850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176851⟩, True.intro⟩, True.intro⟩, step176852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171572 : Forces 17 181 19 [1,3,0,14,18,10,6,0,9,17,11,12,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 28 ?_
  decide +kernel

theorem step171573 : Forces 17 181 19 [1,3,0,14,0,10,6,18,9,17,11,12,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d6106ac735435a92641483c718838c2),(3,p 0x2139ac1e314824418820c2)] ?_
  decide +kernel

theorem step171574 : Forces 17 181 19 [1,3,0,14,0,10,6,0,9,17,11,12,18,8,5,2] [] Required := by
  refine collision 8 10 12 14 26 ?_
  decide +kernel

theorem step153972 : Forces 17 181 18 [1,3,0,14,0,10,6,0,9,17,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step171570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171571⟩, True.intro⟩, step171572⟩, True.intro⟩, True.intro⟩, step171573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153973 : Forces 17 181 18 [1,3,0,14,0,10,6,0,9,0,11,12,17,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step126538 : Forces 17 181 17 [1,3,0,14,0,10,6,0,9,0,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step153968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153969⟩, True.intro⟩, step153970⟩, True.intro⟩, True.intro⟩, step153971⟩, True.intro⟩, step153972⟩, True.intro⟩, True.intro⟩, step153973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100438 : Forces 17 181 16 [1,3,0,14,0,10,6,0,9,0,11,12,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step126538
  decide +kernel

theorem step80018 : Forces 17 181 15 [1,3,0,14,0,10,6,0,9,0,11,12,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100438
  decide +kernel

theorem step80019 : Forces 17 181 15 [1,3,0,0,14,10,6,0,9,0,11,12,0,8,5,2] [] Required := by
  refine priced 9996 [(156,p 0x2141ac20d5a1354932620e2d061482933c718838c2),(214,p 0x2141ac20d59d3549325a0e29061282913c718838c2),(156,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(117,p 0x2141ac20d59b31492a520e250610828f2c418820c2),(585,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step80020 : Forces 17 181 15 [1,3,0,0,0,10,6,14,9,0,11,12,0,8,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step80021 : Forces 17 181 15 [1,3,0,0,0,10,6,0,9,14,11,12,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step80022 : Forces 17 181 15 [1,3,0,0,0,10,6,0,9,0,11,12,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step63883 : Forces 17 181 14 [1,3,0,0,0,10,6,0,9,0,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step80016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80017⟩, step80018⟩, step80019⟩, True.intro⟩, True.intro⟩, step80020⟩, True.intro⟩, step80021⟩, True.intro⟩, True.intro⟩, step80022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41879 : Forces 17 181 13 [1,3,0,0,0,10,6,0,9,0,11,12,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63883
  decide +kernel

theorem step41880 : Forces 17 181 13 [1,3,0,0,0,10,6,0,9,0,11,0,12,8,5,2] [] Required := by
  refine priced 9997 [(277,p 0x21418b3662925cb41c520c4d13c718838c2),(514,p 0x21398b325a9254a41c4a0c3cf24418820c2),(72,p 0x1b318b2e5a924c941c4a0c3cd24418820c2),(11,p 0x1b318b2e5a924c941c420c3cb24318818c2),(760,p 0xc98c597294922420e3491c318818c2),(463,p 0xa5282108)] ?_
  decide +kernel

theorem step21811 : Forces 17 181 12 [1,3,0,0,0,10,6,0,9,0,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step41873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41874⟩, step41875⟩, step41876⟩, True.intro⟩, True.intro⟩, step41877⟩, True.intro⟩, step41878⟩, True.intro⟩, step41879⟩, step41880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41881 : Forces 17 181 13 [1,3,0,0,0,10,6,0,9,0,0,11,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b10b6629264b41c520c4cf34618830c2),(4,p 0x8506b10b662925cb41c520c44f34618830c2),(12,p 0x8506b0eb662925ca41c4a0c44f34518828c2),(8,p 0x84d6b0cb25a9254941c420c3cb24418820c2),(4,p 0x6b5a657294922420e3491c318818c2),(2,p 0x6b5a5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step41882 : Forces 17 181 13 [1,3,12,0,0,10,6,0,9,0,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step41883 : Forces 17 181 13 [1,3,0,12,0,10,6,0,9,0,0,11,0,8,5,2] [] Required := by
  refine priced 10001 [(161,p 0x42835885f354932620e2d062641483c718838c2),(162,p 0x42835875931492a520e25062239482c518828c2),(483,p 0x4283586d931492a520e25061e39482c518828c2),(162,p 0x4283586d931492a520e25061e39482c418820c2),(645,p 0xb94a50842018c6)] ?_
  decide +kernel

theorem step41884 : Forces 17 181 13 [1,3,0,0,12,10,6,0,9,0,0,11,0,8,5,2] [] Required := by
  refine priced 9999 [(193,p 0x428358861354932620e29061482913c718838c2),(145,p 0x42835885b3149325a0e290612828f34618830c2),(435,p 0x42835875931492a520e250610828f2c518828c2),(145,p 0x1ad69954a52499083891c318818c2),(193,p 0x6b5a65529491084091c318818c2),(145,p 0x6b5a5d529491084091c318818c2)] ?_
  decide +kernel

theorem step41885 : Forces 17 181 13 [1,3,0,0,0,10,6,12,9,0,0,11,0,8,5,2] [] Required := by
  refine priced 10003 [(494,p 0x42835885b314918a40b51c528c4cf34618830c2),(247,p 0x2141ac32c96a48a520528e44f24418820c2),(247,p 0x109ad61964b52452903cb24418820c2),(370,p 0x35ad2e52942c91c318818c2)] ?_
  decide +kernel

theorem step41886 : Forces 17 181 13 [1,3,0,0,0,10,6,0,9,12,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(106,p 0x4283588505a872d264c41c5a0c5513c718838c2),(52,p 0x4283588505a86ad264c41c5a0c5513c718838c2),(106,p 0x4283588505a86ad264c41c5a0c4d13c718838c2),(158,p 0x4283586cc5a862d254a41c4a0c44f2c518828c2),(422,p 0x4283586cc5a862d254a41c4a0c3cf2c418820c2),(185,p 0x1ad68b5ac42102c91c318818c2),(369,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step80023 : Forces 17 181 15 [1,3,0,0,0,10,6,0,9,0,12,11,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step80024 : Forces 17 181 15 [1,3,14,0,0,10,6,0,9,0,12,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step153974 : Forces 17 181 18 [1,3,0,14,0,10,6,0,9,0,12,11,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step153975 : Forces 17 181 18 [1,3,17,14,0,10,6,0,9,0,12,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step153976 : Forces 17 181 18 [1,3,0,14,17,10,6,0,9,0,12,11,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d6106acd98a4992d0714830941442083c718838c2),(2,p 0x8506b0735664c524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step153977 : Forces 17 181 18 [1,3,0,14,0,10,6,17,9,0,12,11,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step171575 : Forces 17 181 19 [1,3,0,14,0,10,6,0,9,17,12,11,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step176854 : Forces 17 181 20 [1,3,18,14,0,10,6,0,9,17,12,11,0,8,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d071483131ca40c51862883142),(4,p 0x42835841ab1ad5172d071483111ca40c51862883142),(12,p 0x42835839ab1ad51729071283111ca40c51852882942),(8,p 0x2135ac2a4a0e21061e2948),(4,p 0x6b5a44841c314a),(2,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step176855 : Forces 17 181 20 [1,3,18,14,19,10,6,0,9,17,12,11,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 29 ?_
  decide +kernel

theorem step176856 : Forces 17 181 20 [1,3,18,14,0,10,6,19,9,17,12,11,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 35 ?_
  decide +kernel

theorem step176857 : Forces 17 181 20 [1,3,18,14,0,10,6,0,9,17,12,11,19,8,5,2] [] Required := by
  refine collision 2 4 12 15 32 ?_
  decide +kernel

theorem step171576 : Forces 17 181 19 [1,3,18,14,0,10,6,0,9,17,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step176854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176855⟩, True.intro⟩, True.intro⟩, step176856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171577 : Forces 17 181 19 [1,3,0,14,18,10,6,0,9,17,12,11,0,8,5,2] [] Required := by
  refine priced 15 [(1,p 0x8506b0835639aa1ad4992d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step171578 : Forces 17 181 19 [1,3,0,14,0,10,6,18,9,17,12,11,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d6106ac735435a92641483c718838c2),(3,p 0x2139ac1e314824418820c2)] ?_
  decide +kernel

theorem step171579 : Forces 17 181 19 [1,3,0,14,0,10,6,0,9,17,12,11,18,8,5,2] [] Required := by
  refine collision 8 10 12 14 26 ?_
  decide +kernel

theorem step153978 : Forces 17 181 18 [1,3,0,14,0,10,6,0,9,17,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step171575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171576⟩, True.intro⟩, step171577⟩, True.intro⟩, True.intro⟩, step171578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153979 : Forces 17 181 18 [1,3,0,14,0,10,6,0,9,0,12,11,17,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step126539 : Forces 17 181 17 [1,3,0,14,0,10,6,0,9,0,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step153974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153975⟩, True.intro⟩, step153976⟩, True.intro⟩, True.intro⟩, step153977⟩, True.intro⟩, step153978⟩, True.intro⟩, True.intro⟩, step153979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100439 : Forces 17 181 16 [1,3,0,14,0,10,6,0,9,0,12,11,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step126539
  decide +kernel

theorem step80025 : Forces 17 181 15 [1,3,0,14,0,10,6,0,9,0,12,11,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step100439
  decide +kernel

theorem step80026 : Forces 17 181 15 [1,3,0,0,14,10,6,0,9,0,12,11,0,8,5,2] [] Required := by
  refine priced 9996 [(156,p 0x2141ac20d5a1354932620e2d061482933c718838c2),(214,p 0x2141ac20d59d3549325a0e29061282913c718838c2),(156,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(117,p 0x2141ac20d59b31492a520e250610828f2c418820c2),(585,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step80027 : Forces 17 181 15 [1,3,0,0,0,10,6,14,9,0,12,11,0,8,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step80028 : Forces 17 181 15 [1,3,0,0,0,10,6,0,9,14,12,11,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step80029 : Forces 17 181 15 [1,3,0,0,0,10,6,0,9,0,12,11,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step63884 : Forces 17 181 14 [1,3,0,0,0,10,6,0,9,0,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step80023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80024⟩, step80025⟩, step80026⟩, True.intro⟩, True.intro⟩, step80027⟩, True.intro⟩, step80028⟩, True.intro⟩, True.intro⟩, step80029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41887 : Forces 17 181 13 [1,3,0,0,0,10,6,0,9,0,12,11,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step63884
  decide +kernel

theorem step41888 : Forces 17 181 13 [1,3,0,0,0,10,6,0,9,0,0,11,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629264b41c520c4cf34618830c2),(4,p 0x10b662925cb41c520c44f34618830c2),(12,p 0xeb662925ca41c4a0c44f34518828c2),(8,p 0xcb25a9254941c420c3cb24418820c2),(4,p 0x657294922420e3491c318818c2),(2,p 0x5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step21812 : Forces 17 181 12 [1,3,0,0,0,10,6,0,9,0,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step41881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41882⟩, step41883⟩, step41884⟩, True.intro⟩, True.intro⟩, step41885⟩, True.intro⟩, step41886⟩, step41887⟩, True.intro⟩, step41888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21813 : Forces 17 181 12 [1,3,0,0,0,10,6,0,9,0,0,0,11,8,5,2] [] Required := by
  refine priced 10001 [(667,p 0x42eb25a9254941c4a0c3cd24418820c2),(666,p 0x3acae5a924c941c420c3cb24418820c2),(667,p 0x1b5d7294926420e3cb1c318818c2),(1333,p 0x17294a162108)] ?_
  decide +kernel

theorem step8987 : Forces 17 181 11 [1,3,0,0,0,10,6,0,9,0,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21806⟩, step21807⟩, step21808⟩, True.intro⟩, True.intro⟩, step21809⟩, True.intro⟩, step21810⟩, step21811⟩, step21812⟩, step21813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8988 : Forces 17 181 11 [1,3,0,0,0,0,6,10,9,0,0,0,0,8,5,2] [] Required := by
  refine priced 1000003 [(21505,p 0x10c30b66292314816a3954cf34618830c2),(64517,p 0x10c2db262922d4816a39344f2c518828c2),(10752,p 0x430b6b94a4912c91c318818c2),(43011,p 0xdb2b94a50f2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
