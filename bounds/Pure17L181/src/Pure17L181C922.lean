import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3979 : Forces 17 181 10 [1,3,0,0,8,0,0,0,0,0,0,9,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x2141ac42db2baa990628f34618830c2),(2,p 0x2141ac3acb2baa990628f2c518828c2),(3,p 0x5d54d13c631818c6)] ?_
  decide +kernel

theorem step3980 : Forces 17 181 10 [1,3,0,0,8,0,0,0,0,0,0,0,9,6,5,2] [] Required := by
  refine priced 10001 [(93,p 0x10bedb2baa992628f34518828c2),(655,p 0x10badb2baa990628f34518828c2),(93,p 0x10bacaebaa990628f2c518828c2),(94,p 0xdb2baaaa678e628b1c318818c2),(186,p 0xcb2baa9a278c628b1c318818c2),(94,p 0xcaebaa8a278c62891c318818c2),(93,p 0xcaebaa89e68c62891c318818c2),(94,p 0x2ebaa89e68c62891c318818c2)] ?_
  decide +kernel

theorem step3981 : Forces 17 181 10 [1,3,0,0,0,8,0,0,0,0,0,0,0,6,5,2] [9] Required := by
  refine priced 282 [(4,p 0x430c2db2cae51cc4cf34618830c2),(4,p 0x430c2db2bae51cc44f34618830c2),(12,p 0x430badb2baa49cc44f34518828c2),(8,p 0x42db2caeaa641cc3cb24418820c2),(4,p 0x36cb2baa8a239cc3491c318818c2),(2,p 0xdb2baa9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step3982 : Forces 17 181 10 [1,3,9,0,0,8,0,0,0,0,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 13 16 13 ?_
  decide +kernel

theorem step3983 : Forces 17 181 10 [1,3,0,9,0,8,0,0,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(33,p 0x218616d965728e622414834618830c2),(261,p 0x218616d95d524e622394834618830c2),(98,p 0x2185d6595d524e622394834618830c2),(784,p 0x2175965755320e61e314824418820c2),(33,p 0x216d965755120e61e314824418820c2),(33,p 0x216d96574d120e61e314824418820c2),(33,p 0x216d96574d11ce61a314824418820c2),(490,p 0x65755344739c294a),(359,p 0x32baa9a239ce)] ?_
  decide +kernel

theorem step3984 : Forces 17 181 10 [1,3,0,0,9,8,0,0,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 10003 [(172,p 0x2186175965728e61272913c618830c2),(173,p 0x2186175965728e612728f34618830c2),(86,p 0x218617595d528e612728f34618830c2),(172,p 0x218616d95d528e612728f34618830c2),(87,p 0x2185d6595d528e612728f34618830c2),(172,p 0xeb2baeaa688e730b1c318818c2),(172,p 0xeb2baeaa278e73091c318818c2),(173,p 0x36caeaa688e73891c318818c2)] ?_
  decide +kernel

theorem step11643 : Forces 17 181 11 [1,3,0,0,0,8,9,0,0,0,0,0,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x218616d964b41c520c4cf34618830c2),(4,p 0x218616d95cb41c520c44f34618830c2),(12,p 0x2185d6d95ca41c4a0c44f34518828c2),(8,p 0x216d965754941c420c3cb24418820c2),(4,p 0xdb2caeaa2420e3491c318818c2),(2,p 0x36caeaa642102c91c318818c2)] ?_
  decide +kernel

theorem step11644 : Forces 17 181 11 [1,3,10,0,0,8,9,0,0,0,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step11645 : Forces 17 181 11 [1,3,0,10,0,8,9,0,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(379,p 0x10c30b6cae520e250622414834618830c2),(76,p 0x10c2db2baa4a0e25061e394824418820c2),(75,p 0x10becb2baa4a0e21061e394824418820c2),(76,p 0x10bacb2baa4a0e21061e314824418820c2),(606,p 0x10b6cb2baa4a0e21061e314824418820c2),(76,p 0x10b6cb2aa6420e21061e314824418820c2),(454,p 0xcaeaa64210),(455,p 0x32baa4a52)] ?_
  decide +kernel

theorem step11646 : Forces 17 181 11 [1,3,0,0,10,8,9,0,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 10006 [(208,p 0x10c30c2db25a0e2d061482933c718838c2),(149,p 0x10c30b6cb25a0e290612828f34618830c2),(29,p 0x10c2eb6cae520e290612828f34518828c2),(268,p 0x10c2eb6cae520e250610828f34518828c2),(30,p 0x10c2eb2cae520e250610828f34518828c2),(118,p 0x42caebaa990838b1c318818c2),(491,p 0xdb2baa99084091c318818c2)] ?_
  decide +kernel

theorem step11647 : Forces 17 181 11 [1,3,0,0,0,8,9,10,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 10001 [(128,p 0x10c30c2c98940b49c5a4c4d13c618830c2),(42,p 0x10c30b6c96940b49c524c4d13c618830c2),(128,p 0x10c30b6c96940b49c524c4d134618830c2),(85,p 0x10c2eb2b96940a49c4a4c44d24418820c2),(553,p 0x85d65954a4a04a4e3cd24418820c2),(255,p 0x42cb2baa4a503491c318818c2),(554,p 0xdb2baa4a522c91c318818c2),(1021,p 0x195d52529162108)] ?_
  decide +kernel

theorem step52379 : Forces 17 181 13 [1,3,0,0,0,8,9,0,10,0,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30b6629264b41c520c4cf34618830c2),(4,p 0x10c30b662925cb41c520c44f34618830c2),(12,p 0x10c2eb662925ca41c4a0c44f34518828c2),(8,p 0x10b6cb25a9254941c420c3cb24418820c2),(4,p 0x6d9657294922420e3491c318818c2),(2,p 0x6d95ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step52380 : Forces 17 181 13 [1,3,12,0,0,8,9,0,10,0,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36cae52942108162108)] ?_
  decide +kernel

theorem step52381 : Forces 17 181 13 [1,3,0,12,0,8,9,0,10,0,0,0,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x86185b31492e5a0e29062641483c718838c2),(122,p 0x8617d931492e520e25062239482c518828c2),(122,p 0x8616d92d492a4a0e25061e314824418820c2),(732,p 0x85d6572d492a4a0e21061e314824418820c2),(121,p 0x657294a10840529418c6),(1464,p 0xcae5294)] ?_
  decide +kernel

theorem step52382 : Forces 17 181 13 [1,3,0,0,12,8,9,0,10,0,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(357,p 0x86175931492e520e250612828f34618830c2),(357,p 0x86175931492e520e250612828f34518828c2),(715,p 0x216595ca524990838b1c318818c2),(1428,p 0xcae5294)] ?_
  decide +kernel

theorem step52383 : Forces 17 181 13 [1,3,0,0,0,8,9,12,10,0,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x86185b314918a40b51c528c4cf34618830c2),(238,p 0x8616d92d4914a40a51c528c4cf24418820c2),(238,p 0x216d964b52452903cb24418820c2),(477,p 0x36cae52942c91c318818c2)] ?_
  decide +kernel

theorem step52384 : Forces 17 181 13 [1,3,0,0,0,8,9,0,10,12,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(222,p 0x8618505a872d264c41c5a0c5513c718838c2),(222,p 0x85f64c5a85ad254941c4a0c3cd24418820c2),(667,p 0x85d64c5a85ad254941c420c3cd24418820c2),(445,p 0x1b64b5ac42103491c318818c2),(444,p 0x192d6b162108)] ?_
  decide +kernel

theorem step87538 : Forces 17 181 15 [1,3,0,0,0,8,9,0,10,0,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step87539 : Forces 17 181 15 [1,3,14,0,0,8,9,0,10,0,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step107694 : Forces 17 181 16 [1,3,0,14,0,8,9,0,10,0,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step107695 : Forces 17 181 16 [1,3,15,14,0,8,9,0,10,0,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step107696 : Forces 17 181 16 [1,3,0,14,15,8,9,0,10,0,12,0,0,6,5,2] [] Required := by
  refine priced 10003 [(148,p 0x2185062cd98a4992d0714830941442083c718838c2),(74,p 0x2185062cd98a4972d0714830941442083c718838c2),(148,p 0x10c283166cc524b96838a4184a0a34618830c2),(371,p 0x10c283166cc524b96838a418420a34618830c2),(74,p 0x85b318b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step107697 : Forces 17 181 16 [1,3,0,14,0,8,9,15,10,0,12,0,0,6,5,2] [] Required := by
  refine priced 10002 [(794,p 0x10c2731664c5245a9029472239482c518828c2),(317,p 0x85b318b325a9229481e314824418820c2),(79,p 0x42c98c59729491a294824418820c2),(80,p 0x3ac98c59729491a294824418820c2),(476,p 0xc6305294)] ?_
  decide +kernel

theorem step107698 : Forces 17 181 16 [1,3,0,14,0,8,9,0,10,15,12,0,0,6,5,2] [] Required := by
  refine priced 10002 [(833,p 0x10ba6316318a2a4a0e25061e314824418820c2),(834,p 0x10ba6316318a264a0e21061e314824418820c2),(1666,p 0xc630294a)] ?_
  decide +kernel

theorem step135683 : Forces 17 181 17 [1,3,0,14,0,8,9,0,10,0,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step135684 : Forces 17 181 17 [1,3,16,14,0,8,9,0,10,0,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step135685 : Forces 17 181 17 [1,3,0,14,16,8,9,0,10,0,12,15,0,6,5,2] [] Required := by
  refine priced 10005 [(303,p 0x10a0d6106ace98a4972d0714830941442083c718838c2),(303,p 0x10a0d6106acd98a4972d0714830941442083c618830c2),(152,p 0x8506b0835664c524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step135686 : Forces 17 181 17 [1,3,0,14,0,8,9,16,10,0,12,15,0,6,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10a0d6106acd98a48b5205a8e294626414834618830c2),(967,p 0x2139ac325a9229481e314824418820c2),(323,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step173148 : Forces 17 181 19 [1,3,0,14,0,8,9,0,10,16,12,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step173149 : Forces 17 181 19 [1,3,18,14,0,8,9,0,10,16,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step173150 : Forces 17 181 19 [1,3,0,14,18,8,9,0,10,16,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step173151 : Forces 17 181 19 [1,3,0,14,0,8,9,18,10,16,12,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step173152 : Forces 17 181 19 [1,3,0,14,0,8,9,0,10,16,12,15,18,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x325a0e290626394834618830c2),(51,p 0x2e5a0e290622394834618830c2),(100,p 0x2e5a0e250622394834518828c2),(244,p 0x2e520e250622394834518828c2),(99,p 0x2e520e25062239482c518828c2),(300,p 0x2a4a0e21061e314824418820c2),(191,p 0x1321071a294824318818c2),(4,p 0x1321071a29481c318818c2),(4,p 0x1121071a29481c318818c2),(144,p 0x44841c314a1c318818c2),(78,p 0x8420294a1c318818c2),(27,p 0x10840529418c6)] ?_
  decide +kernel

theorem step160094 : Forces 17 181 18 [1,3,0,14,0,8,9,0,10,16,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173149⟩, True.intro⟩, step173150⟩, True.intro⟩, True.intro⟩, step173151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135687 : Forces 17 181 17 [1,3,0,14,0,8,9,0,10,16,12,15,0,6,5,2] [] Required := by
  refine advance 5 7 ?_ step160094
  decide +kernel

theorem step135688 : Forces 17 181 17 [1,3,0,14,0,8,9,0,10,0,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step107699 : Forces 17 181 16 [1,3,0,14,0,8,9,0,10,0,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step135683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135684⟩, True.intro⟩, step135685⟩, True.intro⟩, True.intro⟩, step135686⟩, True.intro⟩, step135687⟩, True.intro⟩, True.intro⟩, step135688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107700 : Forces 17 181 16 [1,3,0,14,0,8,9,0,10,0,12,0,15,6,5,2] [] Required := by
  refine priced 10002 [(833,p 0x109cc5992d492a4a0e25061e314824418820c2),(834,p 0xd98c5972d49264a0e21061e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step87540 : Forces 17 181 15 [1,3,0,14,0,8,9,0,10,0,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107695⟩, True.intro⟩, step107696⟩, True.intro⟩, True.intro⟩, step107697⟩, True.intro⟩, step107698⟩, True.intro⟩, step107699⟩, step107700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87541 : Forces 17 181 15 [1,3,0,0,14,8,9,0,10,0,12,0,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x430a0c59b31492e5a0e290612828f34618830c2),(370,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step87542 : Forces 17 181 15 [1,3,0,0,0,8,9,14,10,0,12,0,0,6,5,2] [] Required := by
  refine priced 9998 [(143,p 0x430a0c59b314918a40b51c528c4d13c618830c2),(71,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(143,p 0x430a0c599314916a40b51c528c4cf34618830c2),(214,p 0x430a0c599314916a40a51c528c4cf2c518828c2),(572,p 0x10b6631664b52452903cb24418820c2),(71,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step107701 : Forces 17 181 16 [1,3,0,0,0,8,9,0,10,14,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step107702 : Forces 17 181 16 [1,3,15,0,0,8,9,0,10,14,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182108162108)] ?_
  decide +kernel

theorem step107703 : Forces 17 181 16 [1,3,0,15,0,8,9,0,10,14,12,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x10ba6316318a2a4a0e21061e314824418820c2),(1666,p 0xc630294a)] ?_
  decide +kernel

theorem step107704 : Forces 17 181 16 [1,3,0,0,15,8,9,0,10,14,12,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2185062c83143589325a0e2d061482933c718838c2),(513,p 0x1d318c1084091c318818c2),(256,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step107705 : Forces 17 181 16 [1,3,0,0,0,8,9,15,10,14,12,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step135689 : Forces 17 181 17 [1,3,0,0,0,8,9,0,10,14,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step135690 : Forces 17 181 17 [1,3,16,0,0,8,9,0,10,14,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step173153 : Forces 17 181 19 [1,3,0,16,0,8,9,0,10,14,12,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step173154 : Forces 17 181 19 [1,3,18,16,0,8,9,0,10,14,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step173155 : Forces 17 181 19 [1,3,0,16,18,8,9,0,10,14,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step173156 : Forces 17 181 19 [1,3,0,16,0,8,9,18,10,14,12,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step173157 : Forces 17 181 19 [1,3,0,16,0,8,9,0,10,14,12,15,18,6,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step160095 : Forces 17 181 18 [1,3,0,16,0,8,9,0,10,14,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173154⟩, True.intro⟩, step173155⟩, True.intro⟩, True.intro⟩, step173156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135691 : Forces 17 181 17 [1,3,0,16,0,8,9,0,10,14,12,15,0,6,5,2] [] Required := by
  refine advance 5 7 ?_ step160095
  decide +kernel

theorem step135692 : Forces 17 181 17 [1,3,0,0,16,8,9,0,10,14,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step135693 : Forces 17 181 17 [1,3,0,0,0,8,9,16,10,14,12,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step135694 : Forces 17 181 17 [1,3,0,0,0,8,9,0,10,14,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step107706 : Forces 17 181 16 [1,3,0,0,0,8,9,0,10,14,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step135689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135690⟩, step135691⟩, step135692⟩, True.intro⟩, True.intro⟩, step135693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107707 : Forces 17 181 16 [1,3,0,0,0,8,9,0,10,14,12,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 15 26 ?_
  decide +kernel

theorem step87543 : Forces 17 181 15 [1,3,0,0,0,8,9,0,10,14,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107702⟩, step107703⟩, step107704⟩, True.intro⟩, True.intro⟩, step107705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107706⟩, step107707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107708 : Forces 17 181 16 [1,3,0,0,0,8,9,0,10,0,12,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step107709 : Forces 17 181 16 [1,3,15,0,0,8,9,0,10,0,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step135695 : Forces 17 181 17 [1,3,0,15,0,8,9,0,10,0,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step135696 : Forces 17 181 17 [1,3,16,15,0,8,9,0,10,0,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step135697 : Forces 17 181 17 [1,3,0,15,16,8,9,0,10,0,12,14,0,6,5,2] [] Required := by
  refine priced 10005 [(303,p 0x10a0d6106ace98a4972d0714830941442083c718838c2),(303,p 0x10a0d6106acd98a4972d0714830941442083c618830c2),(152,p 0x8506b0835664c524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step135698 : Forces 17 181 17 [1,3,0,15,0,8,9,16,10,0,12,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step135699 : Forces 17 181 17 [1,3,0,15,0,8,9,0,10,16,12,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step135700 : Forces 17 181 17 [1,3,0,15,0,8,9,0,10,0,12,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step107710 : Forces 17 181 16 [1,3,0,15,0,8,9,0,10,0,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step135695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135696⟩, True.intro⟩, step135697⟩, True.intro⟩, True.intro⟩, step135698⟩, True.intro⟩, step135699⟩, True.intro⟩, True.intro⟩, step135700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107711 : Forces 17 181 16 [1,3,0,0,15,8,9,0,10,0,12,14,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d59b31492e5a0e290612828f34618830c2),(370,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step107712 : Forces 17 181 16 [1,3,0,0,0,8,9,15,10,0,12,14,0,6,5,2] [] Required := by
  refine priced 9998 [(370,p 0x2141ac20d59b314918a40b51c528c4d134618830c2),(124,p 0x8506b06b5664b52452903cd24418820c2),(617,p 0x42735864b52452903cd24418820c2),(370,p 0x35ad2a52923491c318818c2)] ?_
  decide +kernel

theorem step135701 : Forces 17 181 17 [1,3,0,0,0,8,9,0,10,15,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step135702 : Forces 17 181 17 [1,3,16,0,0,8,9,0,10,15,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step173158 : Forces 17 181 19 [1,3,0,16,0,8,9,0,10,15,12,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step173159 : Forces 17 181 19 [1,3,18,16,0,8,9,0,10,15,12,14,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 37 ?_
  decide +kernel

theorem step173160 : Forces 17 181 19 [1,3,0,16,18,8,9,0,10,15,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step173161 : Forces 17 181 19 [1,3,0,16,0,8,9,18,10,15,12,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step173162 : Forces 17 181 19 [1,3,0,16,0,8,9,0,10,15,12,14,18,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step160096 : Forces 17 181 18 [1,3,0,16,0,8,9,0,10,15,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step173158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173159⟩, True.intro⟩, step173160⟩, True.intro⟩, True.intro⟩, step173161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135703 : Forces 17 181 17 [1,3,0,16,0,8,9,0,10,15,12,14,0,6,5,2] [] Required := by
  refine advance 5 7 ?_ step160096
  decide +kernel

theorem step173163 : Forces 17 181 19 [1,3,0,0,16,8,9,0,10,15,12,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step173164 : Forces 17 181 19 [1,3,18,0,16,8,9,0,10,15,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step173165 : Forces 17 181 19 [1,3,0,18,16,8,9,0,10,15,12,14,0,6,5,2] [] Required := by
  refine collision 3 7 8 12 51 ?_
  decide +kernel

theorem step173166 : Forces 17 181 19 [1,3,0,0,16,8,9,18,10,15,12,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step173167 : Forces 17 181 19 [1,3,0,0,16,8,9,0,10,15,12,14,18,6,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step160097 : Forces 17 181 18 [1,3,0,0,16,8,9,0,10,15,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step173163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173164⟩, step173165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135704 : Forces 17 181 17 [1,3,0,0,16,8,9,0,10,15,12,14,0,6,5,2] [] Required := by
  refine advance 5 7 ?_ step160097
  decide +kernel

theorem step135705 : Forces 17 181 17 [1,3,0,0,0,8,9,16,10,15,12,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step135706 : Forces 17 181 17 [1,3,0,0,0,8,9,0,10,15,12,14,16,6,5,2] [] Required := by
  refine collision 9 11 12 15 27 ?_
  decide +kernel

theorem step107713 : Forces 17 181 16 [1,3,0,0,0,8,9,0,10,15,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step135701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135702⟩, step135703⟩, step135704⟩, True.intro⟩, True.intro⟩, step135705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107714 : Forces 17 181 16 [1,3,0,0,0,8,9,0,10,0,12,14,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step87544 : Forces 17 181 15 [1,3,0,0,0,8,9,0,10,0,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step107708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107709⟩, step107710⟩, step107711⟩, True.intro⟩, True.intro⟩, step107712⟩, True.intro⟩, step107713⟩, True.intro⟩, True.intro⟩, step107714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87545 : Forces 17 181 15 [1,3,0,0,0,8,9,0,10,0,12,0,14,6,5,2] [] Required := by
  refine priced 10001 [(526,p 0x21398b325a9254941c4a0c3cd24418820c2),(527,p 0x1b318b2e52924c941c420c3cb24318818c2),(1579,p 0xc98c597294922420e3491c318818c2),(526,p 0xc63052942108162108)] ?_
  decide +kernel

theorem step71321 : Forces 17 181 14 [1,3,0,0,0,8,9,0,10,0,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87539⟩, step87540⟩, step87541⟩, True.intro⟩, True.intro⟩, step87542⟩, True.intro⟩, step87543⟩, True.intro⟩, step87544⟩, step87545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52385 : Forces 17 181 13 [1,3,0,0,0,8,9,0,10,0,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71321
  decide +kernel

theorem step87546 : Forces 17 181 15 [1,3,0,0,0,8,9,0,10,0,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b10b6629264b41c520c4cf34618830c2),(4,p 0x8506b10b662925cb41c520c44f34618830c2),(12,p 0x8506b0eb662925ca41c4a0c44f34518828c2),(8,p 0x84d6b0cb25a9254941c420c3cb24418820c2),(4,p 0x6b5a657294922420e3491c318818c2),(2,p 0x6b5a5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step87547 : Forces 17 181 15 [1,3,14,0,0,8,9,0,10,0,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step87548 : Forces 17 181 15 [1,3,0,14,0,8,9,0,10,0,0,12,0,6,5,2] [] Required := by
  refine priced 10003 [(702,p 0x42835875931492a520e25062239482c518828c2),(351,p 0x4283586592d492a4a0e25061e314824418820c2),(175,p 0xd6b4b94a508420294a1c318818c2),(1053,p 0x17294a10840529418c6)] ?_
  decide +kernel

theorem step87549 : Forces 17 181 15 [1,3,0,0,14,8,9,0,10,0,0,12,0,6,5,2] [] Required := by
  refine priced 10003 [(370,p 0x42835885b3149325a0e290612828f34618830c2),(371,p 0x42835885b31492e520e290612828f34618830c2),(370,p 0x1ad697294a1084091c318818c2)] ?_
  decide +kernel

theorem step87550 : Forces 17 181 15 [1,3,0,0,0,8,9,14,10,0,0,12,0,6,5,2] [] Required := by
  refine priced 10001 [(571,p 0x2141ac36c96a48a520528e44f2c418820c2),(572,p 0x2141ac32c96a48a520528e44d24418820c2),(286,p 0x35ad2e52942c91c318818c2),(1714,p 0x5ca52859218c6)] ?_
  decide +kernel

theorem step107715 : Forces 17 181 16 [1,3,0,0,0,8,9,0,10,14,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step107716 : Forces 17 181 16 [1,3,15,0,0,8,9,0,10,14,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step107717 : Forces 17 181 16 [1,3,0,15,0,8,9,0,10,14,0,12,0,6,5,2] [] Required := by
  refine priced 10001 [(755,p 0x2141ac3662d431692a520e25062239482c518828c2),(377,p 0x2141ac3262d42d692a4a0e25061e314824418820c2),(189,p 0x35ad16b588420294a1c318818c2),(377,p 0x2d6b10840529418c6)] ?_
  decide +kernel

theorem step107718 : Forces 17 181 16 [1,3,0,0,15,8,9,0,10,14,0,12,0,6,5,2] [] Required := by
  refine priced 10004 [(435,p 0x2141ac426ad431692e520e290612828f34618830c2),(435,p 0x2141ac3662d431692a520e250610828f2c418820c2),(434,p 0x6b5a2d6b1084091c318818c2),(435,p 0x5ad621081218c6)] ?_
  decide +kernel

theorem step107719 : Forces 17 181 16 [1,3,0,0,0,8,9,15,10,14,0,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step135707 : Forces 17 181 17 [1,3,0,0,0,8,9,0,10,14,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step135708 : Forces 17 181 17 [1,3,16,0,0,8,9,0,10,14,15,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step135709 : Forces 17 181 17 [1,3,0,16,0,8,9,0,10,14,15,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x42835835ab2a4a0e25061e314824418820c2),(2,p 0x10840529418c6),(1,p 0x529418c6)] ?_
  decide +kernel

theorem step135710 : Forces 17 181 17 [1,3,0,0,16,8,9,0,10,14,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step135711 : Forces 17 181 17 [1,3,0,0,0,8,9,16,10,14,15,12,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x8506b06b5644f24418820c2),(370,p 0x427b583cd24418820c2),(370,p 0x735a3491c318818c2),(2223,p 0x59218c6)] ?_
  decide +kernel

theorem step135712 : Forces 17 181 17 [1,3,0,0,0,8,9,0,10,14,15,12,16,6,5,2] [] Required := by
  refine collision 9 11 12 16 29 ?_
  decide +kernel

theorem step107720 : Forces 17 181 16 [1,3,0,0,0,8,9,0,10,14,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step135707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135708⟩, step135709⟩, step135710⟩, True.intro⟩, True.intro⟩, step135711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107721 : Forces 17 181 16 [1,3,0,0,0,8,9,0,10,14,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step87551 : Forces 17 181 15 [1,3,0,0,0,8,9,0,10,14,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step107715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107716⟩, step107717⟩, step107718⟩, True.intro⟩, True.intro⟩, step107719⟩, True.intro⟩, True.intro⟩, step107720⟩, True.intro⟩, step107721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107722 : Forces 17 181 16 [1,3,0,0,0,8,9,0,10,0,14,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step107723 : Forces 17 181 16 [1,3,15,0,0,8,9,0,10,0,14,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step107724 : Forces 17 181 16 [1,3,0,15,0,8,9,0,10,0,14,12,0,6,5,2] [] Required := by
  refine priced 10000 [(678,p 0x2141ac1cd59931492a520e25062239482c518828c2),(339,p 0x2141ac1ad5992d492a4a0e25061e314824418820c2),(169,p 0x35ad14a508420294a1c318818c2),(1356,p 0x294a10840529418c6)] ?_
  decide +kernel

theorem step107725 : Forces 17 181 16 [1,3,0,0,15,8,9,0,10,0,14,12,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d59b31492e5a0e290612828f34618830c2),(370,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step107726 : Forces 17 181 16 [1,3,0,0,0,8,9,15,10,0,14,12,0,6,5,2] [] Required := by
  refine priced 9998 [(370,p 0x2141ac20d59b314918a40b51c528c4d134618830c2),(124,p 0x8506b06b5664b52452903cd24418820c2),(617,p 0x42735864b52452903cd24418820c2),(370,p 0x35ad2a52923491c318818c2)] ?_
  decide +kernel

theorem step135713 : Forces 17 181 17 [1,3,0,0,0,8,9,0,10,15,14,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step135714 : Forces 17 181 17 [1,3,16,0,0,8,9,0,10,15,14,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step135715 : Forces 17 181 17 [1,3,0,16,0,8,9,0,10,15,14,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x42835835ab2a4a0e25061e314824418820c2),(2,p 0x10840529418c6),(1,p 0x529418c6)] ?_
  decide +kernel

theorem step173168 : Forces 17 181 19 [1,3,0,0,16,8,9,0,10,15,14,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step173169 : Forces 17 181 19 [1,3,18,0,16,8,9,0,10,15,14,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step173170 : Forces 17 181 19 [1,3,0,18,16,8,9,0,10,15,14,12,0,6,5,2] [] Required := by
  refine collision 3 7 8 12 51 ?_
  decide +kernel

theorem step173171 : Forces 17 181 19 [1,3,0,0,16,8,9,18,10,15,14,12,0,6,5,2] [] Required := by
  refine collision 4 8 8 12 51 ?_
  decide +kernel

theorem step173172 : Forces 17 181 19 [1,3,0,0,16,8,9,0,10,15,14,12,18,6,5,2] [] Required := by
  refine collision 9 11 12 15 29 ?_
  decide +kernel

theorem step160098 : Forces 17 181 18 [1,3,0,0,16,8,9,0,10,15,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step173168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173169⟩, step173170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135716 : Forces 17 181 17 [1,3,0,0,16,8,9,0,10,15,14,12,0,6,5,2] [] Required := by
  refine advance 5 7 ?_ step160098
  decide +kernel

theorem step135717 : Forces 17 181 17 [1,3,0,0,0,8,9,16,10,15,14,12,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step135718 : Forces 17 181 17 [1,3,0,0,0,8,9,0,10,15,14,12,16,6,5,2] [] Required := by
  refine collision 9 11 12 16 29 ?_
  decide +kernel

theorem step107727 : Forces 17 181 16 [1,3,0,0,0,8,9,0,10,15,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step135713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135714⟩, step135715⟩, step135716⟩, True.intro⟩, True.intro⟩, step135717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107728 : Forces 17 181 16 [1,3,0,0,0,8,9,0,10,0,14,12,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step87552 : Forces 17 181 15 [1,3,0,0,0,8,9,0,10,0,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step107722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107723⟩, step107724⟩, step107725⟩, True.intro⟩, True.intro⟩, step107726⟩, True.intro⟩, step107727⟩, True.intro⟩, True.intro⟩, step107728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87553 : Forces 17 181 15 [1,3,0,0,0,8,9,0,10,0,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629264b41c520c4cf34618830c2),(4,p 0x10b662925cb41c520c44f34618830c2),(12,p 0xeb662925ca41c4a0c44f34518828c2),(8,p 0xcb25a9254941c420c3cb24418820c2),(4,p 0x657294922420e3491c318818c2),(2,p 0x5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step71322 : Forces 17 181 14 [1,3,0,0,0,8,9,0,10,0,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step87546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87547⟩, step87548⟩, step87549⟩, True.intro⟩, True.intro⟩, step87550⟩, True.intro⟩, step87551⟩, step87552⟩, True.intro⟩, step87553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52386 : Forces 17 181 13 [1,3,0,0,0,8,9,0,10,0,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71322
  decide +kernel

theorem step52387 : Forces 17 181 13 [1,3,0,0,0,8,9,0,10,0,0,0,12,6,5,2] [] Required := by
  refine priced 10003 [(270,p 0x430b662925cb41c520c44f34618830c2),(271,p 0x42eb662925ca41c4a0c44f34518828c2),(270,p 0x42cae5a9254941c4a0c44f24418820c2),(811,p 0x19657294922420e3491c318818c2),(270,p 0x32b94a5084202108)] ?_
  decide +kernel

theorem step28699 : Forces 17 181 12 [1,3,0,0,0,8,9,0,10,0,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step52379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52380⟩, step52381⟩, step52382⟩, True.intro⟩, True.intro⟩, step52383⟩, True.intro⟩, step52384⟩, step52385⟩, step52386⟩, step52387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11648 : Forces 17 181 11 [1,3,0,0,0,8,9,0,10,0,0,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28699
  decide +kernel

theorem step11649 : Forces 17 181 11 [1,3,0,0,0,8,9,0,0,10,0,0,0,6,5,2] [] Required := by
  refine priced 10007 [(323,p 0x10c30a0b51b64b41c5a0c5513c718838c2),(322,p 0x10bec98b51754941c420c3cd24418820c2),(323,p 0x10bac98b51754941c420c3cd24418820c2),(322,p 0x6d92d6b2642102c91c318818c2),(323,p 0x325ad64c842059218c6)] ?_
  decide +kernel

end Pure17L181
