import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23839 : Forces 17 181 12 [1,3,0,0,0,9,10,0,6,0,0,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c30b6629264b41c520c4cf34618830c2),(4,p 0x10c30b662925cb41c520c44f34618830c2),(12,p 0x10c2eb662925ca41c4a0c44f34518828c2),(8,p 0x10b6cb25a9254941c420c3cb24418820c2),(4,p 0x6d9657294922420e3491c318818c2),(2,p 0x6d95ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step23840 : Forces 17 181 12 [1,3,11,0,0,9,10,0,6,0,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step44630 : Forces 17 181 13 [1,3,0,11,0,9,10,0,6,0,0,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86185b3149325a0e290626394834618830c2),(4,p 0x86185b31492e5a0e290622394834618830c2),(12,p 0x86175b31492e520e250622394834518828c2),(8,p 0x85b6592d492a4a0e21061e294824418820c2),(4,p 0xdb2cae529244841c314a1c318818c2),(2,p 0xdb2b94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step44631 : Forces 17 181 13 [1,3,12,11,0,9,10,0,6,0,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step44632 : Forces 17 181 13 [1,3,0,11,12,9,10,0,6,0,0,0,0,8,5,2] [] Required := by
  refine priced 10001 [(12,p 0x430c2f9ca499310716830a4144a083c718838c2),(6,p 0x2186174e524c98838a4184a0a3c718838c2),(119,p 0x218616cd524c96838a4184a0a3c618830c2),(174,p 0x218616cc524c96838a4184a0a34618830c2),(120,p 0x218616cc524b96838a4184a0a34618830c2),(139,p 0x10c2eb262925ca41c4a0c2c518828c2),(154,p 0x10c2db2629254a41c4a0c2c518828c2),(158,p 0x10b6cb25a9254941c420c24418820c2),(86,p 0x85b6572d49264a0e24418820c2),(55,p 0x1d6595cb5244a1024318818c2),(13,p 0x1b6575cb5244a1024318818c2),(55,p 0x1b6575ca5244a101c318818c2),(39,p 0xdb2baa52921c318818c2)] ?_
  decide +kernel

theorem step44633 : Forces 17 181 13 [1,3,0,11,0,9,10,12,6,0,0,0,0,8,5,2] [] Required := by
  refine priced 999999 [(2445,p 0x430c30a0a48c5205a8e2d462a49483c718838c2),(6866,p 0x430c2d9aa48c5205a8e29462639483c618830c2),(37410,p 0x430c2d98a48c5205a8e294626394834618830c2),(447,p 0x430bec98a48b520528e294626394834518828c2),(94,p 0x430bac98a48b520528e294626394834518828c2),(447,p 0x2185d64c5245a90294722394834518828c2),(2469,p 0x2185b64c5245a9029471e394834518828c2),(446,p 0x2185b64c5245a9029471e39482c518828c2),(17518,p 0x2185b64c5245a9029471e31482c518828c2),(2915,p 0x2185b64c524529029471e31482c518828c2),(518,p 0x10c2cb25a9229481e314824418820c2),(5478,p 0x10b6cb25a9229481e294824418820c2),(20363,p 0x85b6572d491e294824418820c2),(14837,p 0x1b65754a524294a1c318818c2)] ?_
  decide +kernel

theorem step44634 : Forces 17 181 13 [1,3,0,11,0,9,10,0,6,12,0,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x430b662d431692e520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step81555 : Forces 17 181 15 [1,3,0,11,0,9,10,0,6,0,12,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step81556 : Forces 17 181 15 [1,3,14,11,0,9,10,0,6,0,12,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step81557 : Forces 17 181 15 [1,3,0,11,14,9,10,0,6,0,12,0,0,8,5,2] [] Required := by
  refine priced 10006 [(152,p 0x2185062cd98a4992d0714830941442083c718838c2),(151,p 0x2185062cd98a4972d0714830941442083c718838c2),(152,p 0x10c283166cc524b96838a4184a0a34618830c2),(303,p 0x10c283166cc524b96838a418420a34618830c2)] ?_
  decide +kernel

theorem step81558 : Forces 17 181 15 [1,3,0,11,0,9,10,14,6,0,12,0,0,8,5,2] [] Required := by
  refine priced 9999 [(20,p 0x2185062cd98a48c5205a8e29462649483c718838c2),(471,p 0x2185062cd98a48c5205a8e294626394834618830c2),(20,p 0x2185062cc98a48b5205a8e294626394834618830c2),(205,p 0x85d318b325a9229481e314824418820c2),(225,p 0x85b318b325a9229481e294824418820c2),(204,p 0x42d98c5972d491e294824418820c2)] ?_
  decide +kernel

theorem step128691 : Forces 17 181 17 [1,3,0,11,0,9,10,0,6,14,12,0,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step128692 : Forces 17 181 17 [1,3,16,11,0,9,10,0,6,14,12,0,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step128693 : Forces 17 181 17 [1,3,0,11,16,9,10,0,6,14,12,0,0,8,5,2] [] Required := by
  refine priced 9999 [(208,p 0x10c28316398a1ac4992d0714830941442083c718838c2),(209,p 0x10c28316398a1ac4972d0714830941442083c718838c2),(208,p 0x861418b1ac50c624b96838a4184a0a34618830c2),(208,p 0x216cc62c631454941c420c24418820c2)] ?_
  decide +kernel

theorem step128694 : Forces 17 181 17 [1,3,0,11,0,9,10,16,6,14,12,0,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step155565 : Forces 17 181 18 [1,3,0,11,0,9,10,0,6,14,12,16,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step155566 : Forces 17 181 18 [1,3,17,11,0,9,10,0,6,14,12,16,0,8,5,2] [] Required := by
  refine collision 2 4 10 12 28 ?_
  decide +kernel

theorem step155567 : Forces 17 181 18 [1,3,0,11,17,9,10,0,6,14,12,16,0,8,5,2] [] Required := by
  refine collision 3 5 10 12 28 ?_
  decide +kernel

theorem step155568 : Forces 17 181 18 [1,3,0,11,0,9,10,17,6,14,12,16,0,8,5,2] [] Required := by
  refine collision 5 9 9 12 42 ?_
  decide +kernel

theorem step155569 : Forces 17 181 18 [1,3,0,11,0,9,10,0,6,14,12,16,17,8,5,2] [] Required := by
  refine collision 8 11 12 16 32 ?_
  decide +kernel

theorem step128695 : Forces 17 181 17 [1,3,0,11,0,9,10,0,6,14,12,16,0,8,5,2] [] Required := by
  refine splitGap ?_ step155565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155566⟩, True.intro⟩, step155567⟩, True.intro⟩, True.intro⟩, step155568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128696 : Forces 17 181 17 [1,3,0,11,0,9,10,0,6,14,12,0,16,8,5,2] [] Required := by
  refine priced 9999 [(69,p 0x85062c83143989325a0e2d062a49483c718838c2),(764,p 0x84e62c631431892e520e25061e39482c518828c2),(278,p 0x1b318b2a4a0e21061e314824418820c2),(70,p 0xd98c59321071e314824418820c2)] ?_
  decide +kernel

theorem step102039 : Forces 17 181 16 [1,3,0,11,0,9,10,0,6,14,12,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step128691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128692⟩, True.intro⟩, step128693⟩, True.intro⟩, True.intro⟩, step128694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128695⟩, step128696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81559 : Forces 17 181 15 [1,3,0,11,0,9,10,0,6,14,12,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step102039
  decide +kernel

theorem step128697 : Forces 17 181 17 [1,3,0,11,0,9,10,0,6,0,12,14,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step128698 : Forces 17 181 17 [1,3,16,11,0,9,10,0,6,0,12,14,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step128699 : Forces 17 181 17 [1,3,0,11,16,9,10,0,6,0,12,14,0,8,5,2] [] Required := by
  refine priced 9997 [(256,p 0x10a0d6106acd98a4992d0714830941442083c718838c2),(513,p 0x8506b083566cc524b96838a418420a34618830c2)] ?_
  decide +kernel

theorem step128700 : Forces 17 181 17 [1,3,0,11,0,9,10,16,6,0,12,14,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step155570 : Forces 17 181 18 [1,3,0,11,0,9,10,0,6,16,12,14,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step155571 : Forces 17 181 18 [1,3,17,11,0,9,10,0,6,16,12,14,0,8,5,2] [] Required := by
  refine collision 2 4 9 11 28 ?_
  decide +kernel

theorem step155572 : Forces 17 181 18 [1,3,0,11,17,9,10,0,6,16,12,14,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step155573 : Forces 17 181 18 [1,3,0,11,0,9,10,17,6,16,12,14,0,8,5,2] [] Required := by
  refine collision 5 9 9 12 42 ?_
  decide +kernel

theorem step155574 : Forces 17 181 18 [1,3,0,11,0,9,10,0,6,16,12,14,17,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step128701 : Forces 17 181 17 [1,3,0,11,0,9,10,0,6,16,12,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step155570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155571⟩, True.intro⟩, step155572⟩, True.intro⟩, True.intro⟩, step155573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128702 : Forces 17 181 17 [1,3,0,11,0,9,10,0,6,0,12,14,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step102040 : Forces 17 181 16 [1,3,0,11,0,9,10,0,6,0,12,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step128697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128698⟩, True.intro⟩, step128699⟩, True.intro⟩, True.intro⟩, step128700⟩, True.intro⟩, step128701⟩, True.intro⟩, True.intro⟩, step128702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81560 : Forces 17 181 15 [1,3,0,11,0,9,10,0,6,0,12,14,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step102040
  decide +kernel

theorem step81561 : Forces 17 181 15 [1,3,0,11,0,9,10,0,6,0,12,0,14,8,5,2] [] Required := by
  refine priced 10002 [(620,p 0x10a0c59b31492e5a0e290622394834618830c2),(39,p 0x109cc59931492a4a0e25061e314824418820c2),(252,p 0xe98c5972d492a4a0e25061e314824418820c2),(39,p 0xe98c5972d492a4a0e21061e314824418820c2),(97,p 0x74c62cb96a49321071a294824418820c2)] ?_
  decide +kernel

theorem step65508 : Forces 17 181 14 [1,3,0,11,0,9,10,0,6,0,12,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step81555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81556⟩, True.intro⟩, step81557⟩, True.intro⟩, True.intro⟩, step81558⟩, True.intro⟩, step81559⟩, True.intro⟩, step81560⟩, step81561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44635 : Forces 17 181 13 [1,3,0,11,0,9,10,0,6,0,12,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step65508
  decide +kernel

theorem step44636 : Forces 17 181 13 [1,3,0,11,0,9,10,0,6,0,0,12,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586d931492e520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step44637 : Forces 17 181 13 [1,3,0,11,0,9,10,0,6,0,0,0,12,8,5,2] [] Required := by
  refine priced 10002 [(604,p 0x2185b31492e5a0e290622394834618830c2),(96,p 0x216d92d492a4a0e25061e314824418820c2),(194,p 0x1d6572d492a4a0e25061e314824418820c2),(96,p 0x1d6572d492a4a0e21061e314824418820c2),(73,p 0x36cae5a9225081a294824418820c2)] ?_
  decide +kernel

theorem step23841 : Forces 17 181 12 [1,3,0,11,0,9,10,0,6,0,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step44630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44631⟩, True.intro⟩, step44632⟩, True.intro⟩, True.intro⟩, step44633⟩, True.intro⟩, step44634⟩, step44635⟩, step44636⟩, step44637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23842 : Forces 17 181 12 [1,3,0,0,11,9,10,0,6,0,0,0,0,8,5,2] [] Required := by
  refine priced 10000 [(57,p 0x8618613949325a0e2d061482913c718838c2),(28,p 0x86185d3549325a0e2d061482913c718838c2),(170,p 0x86185b35492e5a0e290612828f3c618830c2),(341,p 0x86185b31492e5a0e290612828f34618830c2),(127,p 0x8616d931492e520e250612828f2c518828c2),(43,p 0x216d95cb524990838b1c318818c2),(383,p 0x6d95d529491084091c318818c2)] ?_
  decide +kernel

theorem step23843 : Forces 17 181 12 [1,3,0,0,0,9,10,11,6,0,0,0,0,8,5,2] [] Required := by
  refine priced 999999 [(2445,p 0x861861414918a40b51c5a8c5533c718838c2),(6866,p 0x86185b354918a40b51c528c4cf3c618830c2),(37410,p 0x86185b314918a40b51c528c4cf34618830c2),(447,p 0x8617d9314916a40a51c528c4cf34518828c2),(94,p 0x861759314916a40a51c528c4cf34518828c2),(447,p 0x430bac98a48b520528e44f34518828c2),(2469,p 0x430b6c98a48b520528e3cf34518828c2),(446,p 0x430b6c98a48b520528e3cf2c518828c2),(17518,p 0x430b6c98a48b520528e3cd2c518828c2),(2915,p 0x430b6c98a48a520528e3cd2c518828c2),(518,p 0x2185964b52452903cd24418820c2),(5478,p 0x216d964b52452903cb24418820c2),(20363,p 0x10b6cae5a923cb24418820c2),(14837,p 0xdb2baa52922c91c318818c2)] ?_
  decide +kernel

theorem step44638 : Forces 17 181 13 [1,3,0,0,0,9,10,0,6,11,0,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41c520c4cf34618830c2),(4,p 0x86184d5a862d25cb41c520c44f34618830c2),(12,p 0x86174d5a862d25ca41c4a0c44f34518828c2),(8,p 0x85b64c5a85ad254941c420c3cb24418820c2),(4,p 0x1b6592d6a22420e3491c318818c2),(2,p 0x1b64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step44639 : Forces 17 181 13 [1,3,12,0,0,9,10,0,6,11,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step44640 : Forces 17 181 13 [1,3,0,12,0,9,10,0,6,11,0,0,0,8,5,2] [] Required := by
  refine priced 9997 [(156,p 0x430c282d43d6932620e2d062a49483c718838c2),(156,p 0x430b662d431692e520e25061e39482c518828c2),(938,p 0x42eb262d42d692a4a0e21061e314824418820c2),(625,p 0xc96b58529418c6),(156,p 0x294a)] ?_
  decide +kernel

theorem step44641 : Forces 17 181 13 [1,3,0,0,12,9,10,0,6,11,0,0,0,8,5,2] [] Required := by
  refine priced 10003 [(247,p 0x430c282d43d69325a0e2d061482933c718838c2),(494,p 0x430b662d431692e520e250610828f2c518828c2),(247,p 0x1d6572d6a1084091c318818c2),(370,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step44642 : Forces 17 181 13 [1,3,0,0,0,9,10,12,6,11,0,0,0,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x21861356a18b48c5a05ace4cf34618830c2),(4,p 0x21861356a18b48b5a05ace44f34618830c2),(12,p 0x10c2e9ab50c5a45ad044f34518828c2),(8,p 0x85b64c5a85ad23cb24418820c2),(4,p 0x36cb25ad43491c318818c2),(2,p 0xdb25ad62c91c318818c2)] ?_
  decide +kernel

theorem step44643 : Forces 17 181 13 [1,3,0,0,0,9,10,0,6,11,12,0,0,8,5,2] [] Required := by
  refine priced 9999 [(112,p 0x430a0c590628831264c41c5a0c5533c718838c2),(280,p 0x430a0c590628731264b41c5a0c4d13c718838c2),(168,p 0x42d98c58c628631254941c420c3cd24418820c2),(168,p 0x216cc62c631454941c420c3cd24418820c2),(168,p 0x10b2631654941c420c3cb24418820c2),(365,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step44644 : Forces 17 181 13 [1,3,0,0,0,9,10,0,6,11,0,12,0,8,5,2] [] Required := by
  refine priced 9996 [(269,p 0x4283588505a872d264c41c5a0c5533c718838c2),(337,p 0x4283586cc5a862d254a41c4a0c3cf2c518828c2),(202,p 0x4283586cc5a862d254a41c4a0c3cd24418820c2),(303,p 0x1ad68b5ac42102c91c318818c2),(269,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step44645 : Forces 17 181 13 [1,3,0,0,0,9,10,0,6,11,0,0,12,8,5,2] [] Required := by
  refine priced 9999 [(222,p 0x218505a882d264b41c5a0c5533c718838c2),(445,p 0x216cc5a85ad254a41c4a0c3cf24418820c2),(444,p 0xdae5ad42d6926420e3cb1c318818c2),(222,p 0x195cb5a84a103491c318818c2),(667,p 0x64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step23844 : Forces 17 181 12 [1,3,0,0,0,9,10,0,6,11,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step44638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44639⟩, step44640⟩, step44641⟩, True.intro⟩, True.intro⟩, step44642⟩, True.intro⟩, True.intro⟩, step44643⟩, step44644⟩, step44645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44646 : Forces 17 181 13 [1,3,0,0,0,9,10,0,6,0,11,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step44647 : Forces 17 181 13 [1,3,12,0,0,9,10,0,6,0,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step81562 : Forces 17 181 15 [1,3,0,12,0,9,10,0,6,0,11,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step81563 : Forces 17 181 15 [1,3,14,12,0,9,10,0,6,0,11,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step81564 : Forces 17 181 15 [1,3,0,12,14,9,10,0,6,0,11,0,0,8,5,2] [] Required := by
  refine priced 9997 [(104,p 0x2185062cd98a4992d0714830941442083c718838c2),(104,p 0x2185062cd98a4972d0714830941442083c718838c2),(105,p 0x10c283166cc524b96838a4184a0a34618830c2),(416,p 0x10c283166cc524b96838a418420a34618830c2),(104,p 0x85b318b325a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step81565 : Forces 17 181 15 [1,3,0,12,0,9,10,14,6,0,11,0,0,8,5,2] [] Required := by
  refine priced 9999 [(20,p 0x2185062cd98a48c5205a8e29462649483c718838c2),(471,p 0x2185062cd98a48c5205a8e294626394834618830c2),(20,p 0x2185062cc98a48b5205a8e294626394834618830c2),(205,p 0x85d318b325a9229481e314824418820c2),(225,p 0x85b318b325a9229481e294824418820c2),(204,p 0x42d98c5972d491e294824418820c2)] ?_
  decide +kernel

theorem step128703 : Forces 17 181 17 [1,3,0,12,0,9,10,0,6,14,11,0,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step128704 : Forces 17 181 17 [1,3,16,12,0,9,10,0,6,14,11,0,0,8,5,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step128705 : Forces 17 181 17 [1,3,0,12,16,9,10,0,6,14,11,0,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step128706 : Forces 17 181 17 [1,3,0,12,0,9,10,16,6,14,11,0,0,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0x430a0c58d6286312318826394834618830c2),(555,p 0x10b66316318a1e294824418820c2)] ?_
  decide +kernel

theorem step155575 : Forces 17 181 18 [1,3,0,12,0,9,10,0,6,14,11,16,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step155576 : Forces 17 181 18 [1,3,17,12,0,9,10,0,6,14,11,16,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step155577 : Forces 17 181 18 [1,3,0,12,17,9,10,0,6,14,11,16,0,8,5,2] [] Required := by
  refine priced 15 [(1,p 0x8506b0835639aa1ad4992d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step155578 : Forces 17 181 18 [1,3,0,12,0,9,10,17,6,14,11,16,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step155579 : Forces 17 181 18 [1,3,0,12,0,9,10,0,6,14,11,16,17,8,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step128707 : Forces 17 181 17 [1,3,0,12,0,9,10,0,6,14,11,16,0,8,5,2] [] Required := by
  refine splitGap ?_ step155575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155576⟩, True.intro⟩, step155577⟩, True.intro⟩, True.intro⟩, step155578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128708 : Forces 17 181 17 [1,3,0,12,0,9,10,0,6,14,11,0,16,8,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step102041 : Forces 17 181 16 [1,3,0,12,0,9,10,0,6,14,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step128703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128704⟩, True.intro⟩, step128705⟩, True.intro⟩, True.intro⟩, step128706⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128707⟩, step128708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81566 : Forces 17 181 15 [1,3,0,12,0,9,10,0,6,14,11,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step102041
  decide +kernel

theorem step128709 : Forces 17 181 17 [1,3,0,12,0,9,10,0,6,0,11,14,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step128710 : Forces 17 181 17 [1,3,16,12,0,9,10,0,6,0,11,14,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step128711 : Forces 17 181 17 [1,3,0,12,16,9,10,0,6,0,11,14,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step128712 : Forces 17 181 17 [1,3,0,12,0,9,10,16,6,0,11,14,0,8,5,2] [] Required := by
  refine priced 10001 [(172,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(173,p 0x8506b0735664c5245a90294722394834518828c2),(345,p 0x8506b0735664c5245a9029471e39482c518828c2),(517,p 0x2135ac325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step155580 : Forces 17 181 18 [1,3,0,12,0,9,10,0,6,16,11,14,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step155581 : Forces 17 181 18 [1,3,17,12,0,9,10,0,6,16,11,14,0,8,5,2] [] Required := by
  refine collision 0 4 8 11 33 ?_
  decide +kernel

theorem step155582 : Forces 17 181 18 [1,3,0,12,17,9,10,0,6,16,11,14,0,8,5,2] [] Required := by
  refine priced 15 [(1,p 0x8506b0835639aa1ad4992d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step155583 : Forces 17 181 18 [1,3,0,12,0,9,10,17,6,16,11,14,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step155584 : Forces 17 181 18 [1,3,0,12,0,9,10,0,6,16,11,14,17,8,5,2] [] Required := by
  refine collision 10 12 12 14 25 ?_
  decide +kernel

theorem step128713 : Forces 17 181 17 [1,3,0,12,0,9,10,0,6,16,11,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step155580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155581⟩, True.intro⟩, step155582⟩, True.intro⟩, True.intro⟩, step155583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128714 : Forces 17 181 17 [1,3,0,12,0,9,10,0,6,0,11,14,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step102042 : Forces 17 181 16 [1,3,0,12,0,9,10,0,6,0,11,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step128709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128710⟩, True.intro⟩, step128711⟩, True.intro⟩, True.intro⟩, step128712⟩, True.intro⟩, step128713⟩, True.intro⟩, True.intro⟩, step128714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81567 : Forces 17 181 15 [1,3,0,12,0,9,10,0,6,0,11,14,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step102042
  decide +kernel

theorem step81568 : Forces 17 181 15 [1,3,0,12,0,9,10,0,6,0,11,0,14,8,5,2] [] Required := by
  refine priced 10002 [(620,p 0x10a0c59b31492e5a0e290622394834618830c2),(39,p 0x109cc59931492a4a0e25061e314824418820c2),(252,p 0xe98c5972d492a4a0e25061e314824418820c2),(39,p 0xe98c5972d492a4a0e21061e314824418820c2),(97,p 0x74c62cb96a49321071a294824418820c2)] ?_
  decide +kernel

theorem step65509 : Forces 17 181 14 [1,3,0,12,0,9,10,0,6,0,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step81562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81563⟩, True.intro⟩, step81564⟩, True.intro⟩, True.intro⟩, step81565⟩, True.intro⟩, step81566⟩, True.intro⟩, step81567⟩, step81568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44648 : Forces 17 181 13 [1,3,0,12,0,9,10,0,6,0,11,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step65509
  decide +kernel

theorem step44649 : Forces 17 181 13 [1,3,0,0,12,9,10,0,6,0,11,0,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x430a0c59b31492e5a0e290612828f34618830c2),(370,p 0xd98c61729491084091c318818c2)] ?_
  decide +kernel

theorem step44650 : Forces 17 181 13 [1,3,0,0,0,9,10,12,6,0,11,0,0,8,5,2] [] Required := by
  refine priced 999999 [(2445,p 0x430a0c5a1414918a40b51c5a8c5533c718838c2),(6866,p 0x430a0c59b354918a40b51c528c4cf3c618830c2),(37410,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(447,p 0x4309ec599314916a40a51c528c4cf34518828c2),(94,p 0x4309cc599314916a40a51c528c4cf34518828c2),(447,p 0x2184e62cc98a48b520528e44f34518828c2),(2469,p 0x2184d62cc98a48b520528e3cf34518828c2),(446,p 0x2184d62cc98a48b520528e3cf2c518828c2),(17518,p 0x2184d62cc98a48b520528e3cd2c518828c2),(2915,p 0x2184d62cc98a48a520528e3cd2c518828c2),(518,p 0x10c2631664b52452903cd24418820c2),(5478,p 0x10b6631664b52452903cb24418820c2),(20363,p 0x85b318b2e5a923cb24418820c2),(14837,p 0x1b318c2a52922c91c318818c2)] ?_
  decide +kernel

theorem step44651 : Forces 17 181 13 [1,3,0,0,0,9,10,0,6,12,11,0,0,8,5,2] [] Required := by
  refine priced 9996 [(333,p 0x430a0c590628831264c41c5a0c5533c718838c2),(500,p 0x216cc62c631454941c420c3cd24418820c2),(167,p 0x74c63042103491c318818c2),(500,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step81569 : Forces 17 181 15 [1,3,0,0,0,9,10,0,6,0,11,12,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step81570 : Forces 17 181 15 [1,3,14,0,0,9,10,0,6,0,11,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step128715 : Forces 17 181 17 [1,3,0,14,0,9,10,0,6,0,11,12,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step128716 : Forces 17 181 17 [1,3,16,14,0,9,10,0,6,0,11,12,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step128717 : Forces 17 181 17 [1,3,0,14,16,9,10,0,6,0,11,12,0,8,5,2] [] Required := by
  refine priced 15 [(1,p 0x10a0d6106ace9aa4992d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step128718 : Forces 17 181 17 [1,3,0,14,0,9,10,16,6,0,11,12,0,8,5,2] [] Required := by
  refine priced 303 [(18,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(2,p 0x42835839ab325a9229481e314824418820c2),(8,p 0x2135ac325a9229481e294824418820c2),(9,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step155585 : Forces 17 181 18 [1,3,0,14,0,9,10,0,6,16,11,12,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step155586 : Forces 17 181 18 [1,3,17,14,0,9,10,0,6,16,11,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step155587 : Forces 17 181 18 [1,3,0,14,17,9,10,0,6,16,11,12,0,8,5,2] [] Required := by
  refine priced 15 [(1,p 0x8506b0835639aa1ad4992d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step155588 : Forces 17 181 18 [1,3,0,14,0,9,10,17,6,16,11,12,0,8,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step155589 : Forces 17 181 18 [1,3,0,14,0,9,10,0,6,16,11,12,17,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step128719 : Forces 17 181 17 [1,3,0,14,0,9,10,0,6,16,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step155585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155586⟩, True.intro⟩, step155587⟩, True.intro⟩, True.intro⟩, step155588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128720 : Forces 17 181 17 [1,3,0,14,0,9,10,0,6,0,11,12,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step102043 : Forces 17 181 16 [1,3,0,14,0,9,10,0,6,0,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step128715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128716⟩, True.intro⟩, step128717⟩, True.intro⟩, True.intro⟩, step128718⟩, True.intro⟩, step128719⟩, True.intro⟩, True.intro⟩, step128720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81571 : Forces 17 181 15 [1,3,0,14,0,9,10,0,6,0,11,12,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step102043
  decide +kernel

theorem step81572 : Forces 17 181 15 [1,3,0,0,14,9,10,0,6,0,11,12,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step81573 : Forces 17 181 15 [1,3,0,0,0,9,10,14,6,0,11,12,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(1,p 0x426b5864b52452903cb24418820c2),(1,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step81574 : Forces 17 181 15 [1,3,0,0,0,9,10,0,6,14,11,12,0,8,5,2] [] Required := by
  refine priced 10004 [(144,p 0x2141ac20d5906a8835264c41c5a0c4d13c718838c2),(469,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(36,p 0x8506b073565ca41c4a0c3cd24418820c2),(666,p 0xd6b442102c91c318818c2),(577,p 0x2108)] ?_
  decide +kernel

theorem step81575 : Forces 17 181 15 [1,3,0,0,0,9,10,0,6,0,11,12,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step65510 : Forces 17 181 14 [1,3,0,0,0,9,10,0,6,0,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step81569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81570⟩, step81571⟩, step81572⟩, True.intro⟩, True.intro⟩, step81573⟩, True.intro⟩, step81574⟩, True.intro⟩, True.intro⟩, step81575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44652 : Forces 17 181 13 [1,3,0,0,0,9,10,0,6,0,11,12,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step65510
  decide +kernel

theorem step44653 : Forces 17 181 13 [1,3,0,0,0,9,10,0,6,0,11,0,12,8,5,2] [] Required := by
  refine priced 10001 [(159,p 0x21418b3a6a925cb41c5a0c4cf34618830c2),(476,p 0x21418b3662925cb41c520c44f34618830c2),(317,p 0x1b318b2e5a924c941c420c3cb24418820c2),(159,p 0xd98c5972d4926420e3491c318818c2)] ?_
  decide +kernel

theorem step23845 : Forces 17 181 12 [1,3,0,0,0,9,10,0,6,0,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step44646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44647⟩, step44648⟩, step44649⟩, True.intro⟩, True.intro⟩, step44650⟩, True.intro⟩, step44651⟩, True.intro⟩, step44652⟩, step44653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44654 : Forces 17 181 13 [1,3,0,0,0,9,10,0,6,0,0,11,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b10b6629264b41c520c4cf34618830c2),(4,p 0x8506b10b662925cb41c520c44f34618830c2),(12,p 0x8506b0eb662925ca41c4a0c44f34518828c2),(8,p 0x84d6b0cb25a9254941c420c3cb24418820c2),(4,p 0x6b5a657294922420e3491c318818c2),(2,p 0x6b5a5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step44655 : Forces 17 181 13 [1,3,12,0,0,9,10,0,6,0,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step44656 : Forces 17 181 13 [1,3,0,12,0,9,10,0,6,0,0,11,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586d931492e520e25061e39482c518828c2),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step44657 : Forces 17 181 13 [1,3,0,0,12,9,10,0,6,0,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(73,p 0x4283588613d4932620e2d061482913c718838c2),(330,p 0x42835885b3149325a0e290612828f34618830c2),(256,p 0x42835875931492a520e250610828f2c518828c2),(147,p 0x4283586d931492a520e250610828f2c518828c2),(256,p 0x6b5a65529491084091c318818c2),(183,p 0x6b5a5d529491084091c318818c2)] ?_
  decide +kernel

theorem step44658 : Forces 17 181 13 [1,3,0,0,0,9,10,12,6,0,0,11,0,8,5,2] [] Required := by
  refine priced 10004 [(32,p 0x42835885b314918a40b51c528c4d134618830c2),(483,p 0x42835885b314918a40b51c528c4cf34618830c2),(33,p 0x4283586d9314916a40a51c528c4cf34618830c2),(128,p 0x2141ac36c96a48a520528e44d24418820c2),(33,p 0x2141ac32c96a48a520528e44d24418820c2),(257,p 0x109ad61964b52452903cb24418820c2),(306,p 0x35ad2e52942c91c318818c2)] ?_
  decide +kernel

theorem step44659 : Forces 17 181 13 [1,3,0,0,0,9,10,0,6,12,0,11,0,8,5,2] [] Required := by
  refine priced 10005 [(267,p 0x4283588505a872d264c41c5a0c5533c718838c2),(133,p 0x4283586cc5a862d254a41c4a0c3cf2c518828c2),(400,p 0x4283586cc5a862d254a41c4a0c3cf2c418820c2),(400,p 0x1ad68b5ac42102c91c318818c2),(267,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step81576 : Forces 17 181 15 [1,3,0,0,0,9,10,0,6,0,12,11,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step81577 : Forces 17 181 15 [1,3,14,0,0,9,10,0,6,0,12,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step128721 : Forces 17 181 17 [1,3,0,14,0,9,10,0,6,0,12,11,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step128722 : Forces 17 181 17 [1,3,16,14,0,9,10,0,6,0,12,11,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step128723 : Forces 17 181 17 [1,3,0,14,16,9,10,0,6,0,12,11,0,8,5,2] [] Required := by
  refine priced 15 [(1,p 0x10a0d6106ace9aa4992d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step128724 : Forces 17 181 17 [1,3,0,14,0,9,10,16,6,0,12,11,0,8,5,2] [] Required := by
  refine priced 303 [(18,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(2,p 0x42835839ab325a9229481e314824418820c2),(8,p 0x2135ac325a9229481e294824418820c2),(9,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step155590 : Forces 17 181 18 [1,3,0,14,0,9,10,0,6,16,12,11,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step155591 : Forces 17 181 18 [1,3,17,14,0,9,10,0,6,16,12,11,0,8,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step155592 : Forces 17 181 18 [1,3,0,14,17,9,10,0,6,16,12,11,0,8,5,2] [] Required := by
  refine priced 15 [(1,p 0x8506b0835639aa1ad4992d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step155593 : Forces 17 181 18 [1,3,0,14,0,9,10,17,6,16,12,11,0,8,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step155594 : Forces 17 181 18 [1,3,0,14,0,9,10,0,6,16,12,11,17,8,5,2] [] Required := by
  refine collision 9 11 11 13 28 ?_
  decide +kernel

theorem step128725 : Forces 17 181 17 [1,3,0,14,0,9,10,0,6,16,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step155590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155591⟩, True.intro⟩, step155592⟩, True.intro⟩, True.intro⟩, step155593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128726 : Forces 17 181 17 [1,3,0,14,0,9,10,0,6,0,12,11,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step102044 : Forces 17 181 16 [1,3,0,14,0,9,10,0,6,0,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step128721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128722⟩, True.intro⟩, step128723⟩, True.intro⟩, True.intro⟩, step128724⟩, True.intro⟩, step128725⟩, True.intro⟩, True.intro⟩, step128726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81578 : Forces 17 181 15 [1,3,0,14,0,9,10,0,6,0,12,11,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step102044
  decide +kernel

theorem step81579 : Forces 17 181 15 [1,3,0,0,14,9,10,0,6,0,12,11,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step81580 : Forces 17 181 15 [1,3,0,0,0,9,10,14,6,0,12,11,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(1,p 0x426b5864b52452903cb24418820c2),(1,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step81581 : Forces 17 181 15 [1,3,0,0,0,9,10,0,6,14,12,11,0,8,5,2] [] Required := by
  refine priced 2499 [(111,p 0x2141ac20d5906a8835264c41c620c5533c718838c2),(278,p 0xd6b442102c91c318818c2),(222,p 0x2108)] ?_
  decide +kernel

theorem step81582 : Forces 17 181 15 [1,3,0,0,0,9,10,0,6,0,12,11,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step65511 : Forces 17 181 14 [1,3,0,0,0,9,10,0,6,0,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step81576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81577⟩, step81578⟩, step81579⟩, True.intro⟩, True.intro⟩, step81580⟩, True.intro⟩, step81581⟩, True.intro⟩, True.intro⟩, step81582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44660 : Forces 17 181 13 [1,3,0,0,0,9,10,0,6,0,12,11,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step65511
  decide +kernel

theorem step44661 : Forces 17 181 13 [1,3,0,0,0,9,10,0,6,0,0,11,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629264b41c520c4cf34618830c2),(4,p 0x10b662925cb41c520c44f34618830c2),(12,p 0xeb662925ca41c4a0c44f34518828c2),(8,p 0xcb25a9254941c420c3cb24418820c2),(4,p 0x657294922420e3491c318818c2),(2,p 0x5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step23846 : Forces 17 181 12 [1,3,0,0,0,9,10,0,6,0,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step44654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44655⟩, step44656⟩, step44657⟩, True.intro⟩, True.intro⟩, step44658⟩, True.intro⟩, step44659⟩, step44660⟩, True.intro⟩, step44661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23847 : Forces 17 181 12 [1,3,0,0,0,9,10,0,6,0,0,0,11,8,5,2] [] Required := by
  refine collision 5 7 12 14 19 ?_
  decide +kernel

theorem step9777 : Forces 17 181 11 [1,3,0,0,0,9,10,0,6,0,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step23839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23840⟩, step23841⟩, step23842⟩, True.intro⟩, True.intro⟩, step23843⟩, True.intro⟩, step23844⟩, step23845⟩, step23846⟩, step23847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9778 : Forces 17 181 11 [1,3,0,0,0,9,0,10,6,0,0,0,0,8,5,2] [] Required := by
  refine priced 10000 [(14,p 0x10c30c2729235482e51cc4cf34618830c2),(559,p 0x10c30b6629231482e51cc4cf34618830c2),(14,p 0x10c30b6629231482e51cc44d34618830c2),(56,p 0x10c2cb25a9229482a49cc3cd24418820c2),(112,p 0x10b6cb25a9229482641cc3cd24418820c2),(98,p 0x10b6cae529229482641cc34d24418820c2),(111,p 0x10b6cae529229482641cc34b24418820c2),(14,p 0x1b65754a52439ce3491c318818c2),(217,p 0x6d95ca52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step23848 : Forces 17 181 12 [1,3,0,0,0,9,0,0,6,10,0,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c309ab50c5a4cae51cc4cf34618830c2),(4,p 0x10c309ab50c5a4bae51cc44f34618830c2),(12,p 0x10c2e9ab50c5a4baa49cc44f34518828c2),(8,p 0x10b6c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6d964b5a88a239cc3491c318818c2),(2,p 0x6d92d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step23849 : Forces 17 181 12 [1,3,11,0,0,9,0,0,6,10,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step23850 : Forces 17 181 12 [1,3,0,11,0,9,0,0,6,10,0,0,0,8,5,2] [] Required := by
  refine priced 10006 [(85,p 0x8618505a882d26592ce62a49483c718838c2),(12,p 0x86184e5a86ad265728e626394834618830c2),(96,p 0x86184e5a86ad265728e622394834618830c2),(13,p 0x86184d5a862d265728e622394834618830c2),(423,p 0x8616cc5a862d25d524e61e394834518828c2),(169,p 0x85d64c5a862d255320e61e314824418820c2),(48,p 0x85b64c5a862d255320e61e314824418820c2),(242,p 0x85b64c5a85ad255320e61e314824418820c2),(49,p 0x85b64c5a85ad25531ce61a314824418820c2)] ?_
  decide +kernel

theorem step23851 : Forces 17 181 12 [1,3,0,0,11,9,0,0,6,10,0,0,0,8,5,2] [] Required := by
  refine priced 10004 [(58,p 0x8618505a87ad26572ce61472933c718838c2),(116,p 0x86184e5a86ad265728e614728f34618830c2),(116,p 0x86184d5a86ad25d728e612728f34618830c2),(406,p 0x8617cd5a862d25d528e612728f34618830c2),(174,p 0x1d6572d6a2678e730b1c318818c2),(173,p 0x1b6572d6a2678e73091c318818c2),(145,p 0x1b64b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step23852 : Forces 17 181 12 [1,3,0,0,0,9,11,0,6,10,0,0,0,8,5,2] [] Required := by
  refine priced 9999 [(238,p 0x8618505a87ad264c41c5a0c5533c718838c2),(238,p 0x8616cc5a862d25ca41c4a0c3cf2c518828c2),(476,p 0x85d64c5a85ad254941c420c3cd24418820c2),(238,p 0x1b64b5ac42103491c318818c2),(239,p 0x1b64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step23853 : Forces 17 181 12 [1,3,0,0,0,9,0,11,6,10,0,0,0,8,5,2] [] Required := by
  refine priced 10004 [(580,p 0x86184d5a862d231682e51cc4cf34618830c2),(145,p 0x8616cc5a85ad22d682a49cc3cd24418820c2),(145,p 0x42dae5ad42d692641cc3cd24418820c2),(434,p 0x1b64b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step23854 : Forces 17 181 12 [1,3,0,0,0,9,0,0,6,10,11,0,0,8,5,2] [] Required := by
  refine priced 9998 [(109,p 0x861418b20c50f624cb259cc5533c718838c2),(272,p 0x861418b1cc50d624cae51cc4cf34618830c2),(164,p 0x85b318b18c50c624aa641cc3cd24418820c2),(518,p 0x42d98c58c628aa639cc3cd24418820c2),(109,p 0x1d64c62c99e39cc34924318818c2),(27,p 0x1d64c62c99e39cc3491c318818c2),(27,p 0x1b64c62c99e39cc3491c318818c2),(82,p 0x6cc63099e39cc3491c318818c2),(54,p 0x6cc63089e39cc3491c318818c2)] ?_
  decide +kernel

theorem step44662 : Forces 17 181 13 [1,3,0,0,0,9,0,0,6,10,0,11,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step44663 : Forces 17 181 13 [1,3,12,0,0,9,0,0,6,10,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step44664 : Forces 17 181 13 [1,3,0,12,0,9,0,0,6,10,0,11,0,8,5,2] [] Required := by
  refine priced 10003 [(48,p 0x4283588505a87ad26592ce62a49483c718838c2),(35,p 0x42835884e5a86ad265728e62639483c618830c2),(131,p 0x42835884d5a86ad265728e626394834618830c2),(415,p 0x4283586cc5a862d25d524e61e394834518828c2),(499,p 0x42735864c5a862d255320e61e314824418820c2),(36,p 0xc96b5113c7398294a1c318818c2)] ?_
  decide +kernel

theorem step44665 : Forces 17 181 13 [1,3,0,0,12,9,0,0,6,10,0,11,0,8,5,2] [] Required := by
  refine priced 10004 [(224,p 0x42835884d5a86ad265728e612728f34618830c2),(201,p 0x42835884d5a862d265728e612728f34618830c2),(224,p 0x42835884d5a862d25d528e612728f34618830c2),(22,p 0x4283586cc5a862d25d524e610728f34618830c2),(90,p 0x4283586cc5a862d255524e60e728f2c518828c2),(44,p 0x6b5a2d6b2678e73091c318818c2),(291,p 0x6b5a2d6b2278e73091c318818c2),(45,p 0x2278e73091c318818c2)] ?_
  decide +kernel

theorem step44666 : Forces 17 181 13 [1,3,0,0,0,9,12,0,6,10,0,11,0,8,5,2] [] Required := by
  refine priced 10004 [(230,p 0x4283588505a87ad264c41c5a0c5533c718838c2),(460,p 0x4283586cc5a862d25ca41c4a0c3cf2c518828c2),(115,p 0x42835864c5a862d254a41c4a0c3cd24418820c2),(574,p 0x1ad68b5ac42102c91c318818c2),(115,p 0x294a)] ?_
  decide +kernel

theorem step44667 : Forces 17 181 13 [1,3,0,0,0,9,0,12,6,10,0,11,0,8,5,2] [] Required := by
  refine priced 9997 [(437,p 0x42835884d5a862d231682e51cc4cf34618830c2),(109,p 0x4283586cc5a862d22d682a51cc4cf34618830c2),(328,p 0x4283586cc5a862d22d682a49cc3cd2c418820c2),(383,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step44668 : Forces 17 181 13 [1,3,0,0,0,9,0,0,6,10,12,11,0,8,5,2] [] Required := by
  refine priced 10003 [(159,p 0x42835841ab20d5106a4cb261cc5513c718838c2),(53,p 0x42835841ab20d5106a4cb259cc4d13c718838c2),(370,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(53,p 0x84d6b0aa239cc34b24418820c2),(688,p 0x35ad2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step44669 : Forces 17 181 13 [1,3,0,0,0,9,0,0,6,10,0,11,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4cae51cc4cf34618830c2),(4,p 0x109ab50c5a4bae51cc44f34618830c2),(12,p 0xe9ab50c5a4baa49cc44f34518828c2),(8,p 0xc98b50b5a4aa641cc3cb24418820c2),(4,p 0x64b5a88a239cc3491c318818c2),(2,p 0x2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step23855 : Forces 17 181 12 [1,3,0,0,0,9,0,0,6,10,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step44662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44663⟩, step44664⟩, step44665⟩, True.intro⟩, step44666⟩, step44667⟩, True.intro⟩, True.intro⟩, step44668⟩, True.intro⟩, step44669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23856 : Forces 17 181 12 [1,3,0,0,0,9,0,0,6,10,0,0,11,8,5,2] [] Required := by
  refine priced 10004 [(58,p 0x430a0b5105a4cae59cc5513c718838c2),(609,p 0x42e9ab50c5a4baa51cc44f34518828c2),(87,p 0x42e9ab50c5a4baa49cc44f34518828c2),(203,p 0x3ac96b50b5a4aa239cc34b24418820c2),(318,p 0x32b96b50b5a499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step9779 : Forces 17 181 11 [1,3,0,0,0,9,0,0,6,10,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step23848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23849⟩, step23850⟩, step23851⟩, True.intro⟩, step23852⟩, step23853⟩, True.intro⟩, True.intro⟩, step23854⟩, step23855⟩, step23856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
