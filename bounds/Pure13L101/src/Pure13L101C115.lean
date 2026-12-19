import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23537 : Forces 13 101 9 [1,2,0,0,7,5,0,0,6,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step23538 : Forces 13 101 9 [1,2,8,0,7,5,0,0,6,0,0,4] [] Required := by
  refine priced 10003 [(725,p 0x65931492ea92730939478c41862083102),(289,p 0x32b94a4933c73982908),(580,p 0x195ca52499e39cc),(290,p 0x65729492239ce)] ?_
  decide +kernel

theorem step23539 : Forces 13 101 9 [1,2,0,8,7,5,0,0,6,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0x659314932a92730939441c834618830c2),(222,p 0x65931492a990730739439c82c518828c2),(444,p 0x5ca52839ce),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step52596 : Forces 13 101 10 [1,2,0,0,7,5,8,0,6,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step52597 : Forces 13 101 10 [1,2,9,0,7,5,8,0,6,0,0,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step52598 : Forces 13 101 10 [1,2,0,9,7,5,8,0,6,0,0,4] [] Required := by
  refine priced 4998 [(93,p 0x32c98a499310718830b41452083c718838c2),(35,p 0x32c98a49525071283094144a083c718838c2),(513,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step52599 : Forces 13 101 10 [1,2,0,0,7,5,8,9,6,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step103599 : Forces 13 101 11 [1,2,0,0,7,5,8,0,6,9,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step103600 : Forces 13 101 11 [1,2,10,0,7,5,8,0,6,9,0,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step103601 : Forces 13 101 11 [1,2,0,10,7,5,8,0,6,9,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step103602 : Forces 13 101 11 [1,2,0,0,7,5,8,10,6,9,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step169276 : Forces 13 101 12 [1,2,0,0,7,5,8,0,6,9,10,4] [11] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step169277 : Forces 13 101 12 [1,2,11,0,7,5,8,0,6,9,10,4] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step169278 : Forces 13 101 12 [1,2,0,11,7,5,8,0,6,9,10,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step169279 : Forces 13 101 12 [1,2,0,0,7,5,8,11,6,9,10,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step103603 : Forces 13 101 11 [1,2,0,0,7,5,8,0,6,9,10,4] [] Required := by
  refine splitGap ?_ step169276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169277⟩, step169278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52600 : Forces 13 101 10 [1,2,0,0,7,5,8,0,6,9,0,4] [] Required := by
  refine splitGap ?_ step103599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103600⟩, step103601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103602⟩, True.intro⟩, True.intro⟩, step103603⟩, True.intro⟩
  decide +kernel

theorem step52601 : Forces 13 101 10 [1,2,0,0,7,5,8,0,6,0,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step23540 : Forces 13 101 9 [1,2,0,0,7,5,8,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step52596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52597⟩, step52598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52599⟩, True.intro⟩, step52600⟩, step52601⟩, True.intro⟩
  decide +kernel

theorem step23541 : Forces 13 101 9 [1,2,0,0,7,5,0,8,6,0,0,4] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step52602 : Forces 13 101 10 [1,2,0,0,7,5,0,0,6,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step52603 : Forces 13 101 10 [1,2,9,0,7,5,0,0,6,8,0,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step52604 : Forces 13 101 10 [1,2,0,9,7,5,0,0,6,8,0,4] [] Required := by
  refine priced 9996 [(333,p 0x3262d4316932b94730939441c834618830c2),(500,p 0x3262d431692ea92730839439c834618830c2),(334,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step52605 : Forces 13 101 10 [1,2,0,0,7,5,9,0,6,8,0,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step52606 : Forces 13 101 10 [1,2,0,0,7,5,0,9,6,8,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step103604 : Forces 13 101 11 [1,2,0,0,7,5,0,0,6,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step103605 : Forces 13 101 11 [1,2,10,0,7,5,0,0,6,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103606 : Forces 13 101 11 [1,2,0,10,7,5,0,0,6,8,9,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step103607 : Forces 13 101 11 [1,2,0,0,7,5,10,0,6,8,9,4] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step103608 : Forces 13 101 11 [1,2,0,0,7,5,0,10,6,8,9,4] [] Required := by
  refine priced 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step52607 : Forces 13 101 10 [1,2,0,0,7,5,0,0,6,8,9,4] [] Required := by
  refine splitGap ?_ step103604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103605⟩, step103606⟩, True.intro⟩, True.intro⟩, step103607⟩, step103608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23542 : Forces 13 101 9 [1,2,0,0,7,5,0,0,6,8,0,4] [] Required := by
  refine splitGap ?_ step52602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52603⟩, step52604⟩, True.intro⟩, True.intro⟩, step52605⟩, step52606⟩, True.intro⟩, True.intro⟩, step52607⟩, True.intro⟩
  decide +kernel

theorem step23543 : Forces 13 101 9 [1,2,0,0,7,5,0,0,6,0,8,4] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step10808 : Forces 13 101 8 [1,2,0,0,7,5,0,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step23537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23538⟩, step23539⟩, True.intro⟩, True.intro⟩, step23540⟩, step23541⟩, True.intro⟩, step23542⟩, step23543⟩, True.intro⟩
  decide +kernel

theorem step23544 : Forces 13 101 9 [1,2,0,0,0,5,7,0,6,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step23545 : Forces 13 101 9 [1,2,8,0,0,5,7,0,6,0,0,4] [] Required := by
  refine priced 10000 [(345,p 0x6593149325a0e29062678c41862083102),(689,p 0x6593149264a0e21061e68841842082102),(345,p 0xcaa529225081a2108),(1035,p 0x3252942108162108)] ?_
  decide +kernel

theorem step23546 : Forces 13 101 9 [1,2,0,8,0,5,7,0,6,0,0,4] [] Required := by
  refine priced 10002 [(476,p 0x65931492a520e25062239482c518828c2),(476,p 0x65931492a4a0e25061e394824418820c2),(477,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step52608 : Forces 13 101 10 [1,2,0,0,8,5,7,0,6,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step52609 : Forces 13 101 10 [1,2,9,0,8,5,7,0,6,0,0,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step52610 : Forces 13 101 10 [1,2,0,9,8,5,7,0,6,0,0,4] [] Required := by
  refine priced 4998 [(93,p 0x32c98a499310718830b41452083c718838c2),(35,p 0x32c98a49525071283094144a083c718838c2),(513,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step52611 : Forces 13 101 10 [1,2,0,0,8,5,7,9,6,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step103609 : Forces 13 101 11 [1,2,0,0,8,5,7,0,6,9,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step103610 : Forces 13 101 11 [1,2,10,0,8,5,7,0,6,9,0,4] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step103611 : Forces 13 101 11 [1,2,0,10,8,5,7,0,6,9,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step103612 : Forces 13 101 11 [1,2,0,0,8,5,7,10,6,9,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step169280 : Forces 13 101 12 [1,2,0,0,8,5,7,0,6,9,10,4] [11] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step169281 : Forces 13 101 12 [1,2,11,0,8,5,7,0,6,9,10,4] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step169282 : Forces 13 101 12 [1,2,0,11,8,5,7,0,6,9,10,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step169283 : Forces 13 101 12 [1,2,0,0,8,5,7,11,6,9,10,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step103613 : Forces 13 101 11 [1,2,0,0,8,5,7,0,6,9,10,4] [] Required := by
  refine splitGap ?_ step169280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169281⟩, step169282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52612 : Forces 13 101 10 [1,2,0,0,8,5,7,0,6,9,0,4] [] Required := by
  refine splitGap ?_ step103609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103610⟩, step103611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103612⟩, True.intro⟩, True.intro⟩, step103613⟩, True.intro⟩
  decide +kernel

theorem step52613 : Forces 13 101 10 [1,2,0,0,8,5,7,0,6,0,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step23547 : Forces 13 101 9 [1,2,0,0,8,5,7,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step52608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52609⟩, step52610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52611⟩, True.intro⟩, step52612⟩, step52613⟩, True.intro⟩
  decide +kernel

theorem step23548 : Forces 13 101 9 [1,2,0,0,0,5,7,8,6,0,0,4] [] Required := by
  refine priced 10002 [(250,p 0x659314918a40b51c528c4d13c618830c2),(438,p 0x659314916a40a51c528c4cd24418820c2),(187,p 0xcb262923cd24418820c2),(500,p 0xcae52923cb24418820c2)] ?_
  decide +kernel

theorem step52614 : Forces 13 101 10 [1,2,0,0,0,5,7,0,6,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step52615 : Forces 13 101 10 [1,2,9,0,0,5,7,0,6,8,0,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step52616 : Forces 13 101 10 [1,2,0,9,0,5,7,0,6,8,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step52617 : Forces 13 101 10 [1,2,0,0,9,5,7,0,6,8,0,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step52618 : Forces 13 101 10 [1,2,0,0,0,5,7,9,6,8,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step52619 : Forces 13 101 10 [1,2,0,0,0,5,7,0,6,8,9,4] [] Required := by
  refine priced 10000 [(667,p 0x54941c420c3cf24418820c2),(666,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cb1c318818c2)] ?_
  decide +kernel

theorem step23549 : Forces 13 101 9 [1,2,0,0,0,5,7,0,6,8,0,4] [] Required := by
  refine splitGap ?_ step52614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52615⟩, step52616⟩, step52617⟩, True.intro⟩, True.intro⟩, step52618⟩, True.intro⟩, True.intro⟩, step52619⟩, True.intro⟩
  decide +kernel

theorem step23550 : Forces 13 101 9 [1,2,0,0,0,5,7,0,6,0,8,4] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step10809 : Forces 13 101 8 [1,2,0,0,0,5,7,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step23544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23545⟩, step23546⟩, step23547⟩, True.intro⟩, True.intro⟩, step23548⟩, True.intro⟩, step23549⟩, step23550⟩, True.intro⟩
  decide +kernel

theorem step23551 : Forces 13 101 9 [1,2,0,0,0,5,0,7,6,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step23552 : Forces 13 101 9 [1,2,8,0,0,5,0,7,6,0,0,4] [] Required := by
  refine priced 9998 [(476,p 0x659314918a41528e62678c41862083102),(476,p 0x6592d4914a41320e61a58841842082102),(1429,p 0x3252941ce7162108),(476,p 0xc94a50739c294a)] ?_
  decide +kernel

theorem step23553 : Forces 13 101 9 [1,2,0,8,0,5,0,7,6,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x659314918a41728e626414834618830c2),(83,p 0x659314918a41524e622394834618830c2),(667,p 0x6592d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step23554 : Forces 13 101 9 [1,2,0,0,8,5,0,7,6,0,0,4] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step23555 : Forces 13 101 9 [1,2,0,0,0,5,8,7,6,0,0,4] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step23556 : Forces 13 101 9 [1,2,0,0,0,5,0,7,6,8,0,4] [] Required := by
  refine priced 80 [(3,p 0x64c5a862d231682a49cc44d34618830c2),(2,p 0x64c5a862d231682a49cc44d2c418820c2),(5,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step52620 : Forces 13 101 10 [1,2,0,0,0,5,0,7,6,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step52621 : Forces 13 101 10 [1,2,9,0,0,5,0,7,6,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52622 : Forces 13 101 10 [1,2,0,9,0,5,0,7,6,0,8,4] [] Required := by
  refine priced 10002 [(83,p 0x19314918a41728e626414834618830c2),(417,p 0x19314918a41524e622394834618830c2),(167,p 0x19314916a41324e61e314824418820c2),(500,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step103614 : Forces 13 101 11 [1,2,0,0,9,5,0,7,6,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step103615 : Forces 13 101 11 [1,2,10,0,9,5,0,7,6,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103616 : Forces 13 101 11 [1,2,0,10,9,5,0,7,6,0,8,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step103617 : Forces 13 101 11 [1,2,0,0,9,5,10,7,6,0,8,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step103618 : Forces 13 101 11 [1,2,0,0,9,5,0,7,6,10,8,4] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step52623 : Forces 13 101 10 [1,2,0,0,9,5,0,7,6,0,8,4] [] Required := by
  refine splitGap ?_ step103614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103615⟩, step103616⟩, True.intro⟩, True.intro⟩, step103617⟩, True.intro⟩, True.intro⟩, step103618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52624 : Forces 13 101 10 [1,2,0,0,0,5,9,7,6,0,8,4] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step52625 : Forces 13 101 10 [1,2,0,0,0,5,0,7,6,9,8,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step23557 : Forces 13 101 9 [1,2,0,0,0,5,0,7,6,0,8,4] [] Required := by
  refine splitGap ?_ step52620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52621⟩, step52622⟩, step52623⟩, True.intro⟩, step52624⟩, True.intro⟩, True.intro⟩, step52625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10810 : Forces 13 101 8 [1,2,0,0,0,5,0,7,6,0,0,4] [] Required := by
  refine splitGap ?_ step23551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23552⟩, step23553⟩, step23554⟩, True.intro⟩, step23555⟩, True.intro⟩, True.intro⟩, step23556⟩, step23557⟩, True.intro⟩
  decide +kernel

theorem step23558 : Forces 13 101 9 [1,2,0,0,0,5,0,0,6,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca649cc44f2c518828c2),(1,p 0xc98b50c5a49a641cc3cd24418820c2),(1,p 0x64c5a89a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step23559 : Forces 13 101 9 [1,2,8,0,0,5,0,0,6,7,0,4] [] Required := by
  refine priced 10003 [(242,p 0x64c5a862d265528e62678c41862083102),(81,p 0x64c5a862d25d320e61e68c41852082902),(564,p 0x64c5a862d255320e61e68841842082102),(242,p 0x64c5a862d24d320e61e68841842082102),(81,p 0x64c5a862d24d11ce61e68841842082102),(725,p 0x325ad44cf1ce61a2108)] ?_
  decide +kernel

theorem step23560 : Forces 13 101 9 [1,2,0,8,0,5,0,0,6,7,0,4] [] Required := by
  refine priced 9999 [(217,p 0x64c5a862d265524e622394834618830c2),(218,p 0x64c5a862d265524e622394834518828c2),(435,p 0x64c5a862d255320e61e394824418820c2),(434,p 0x64c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step23561 : Forces 13 101 9 [1,2,0,0,8,5,0,0,6,7,0,4] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step23562 : Forces 13 101 9 [1,2,0,0,0,5,8,0,6,7,0,4] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step23563 : Forces 13 101 9 [1,2,0,0,0,5,0,8,6,7,0,4] [] Required := by
  refine priced 80 [(3,p 0x64c5a862d231682a49cc44d34618830c2),(2,p 0x64c5a862d231682a49cc44d2c418820c2),(5,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step23564 : Forces 13 101 9 [1,2,0,0,0,5,0,0,6,7,8,4] [] Required := by
  refine priced 10 [(1,p 0xaa641cc3cd24418820c2),(1,p 0xaa239cc3cd24318818c2)] ?_
  decide +kernel

theorem step10811 : Forces 13 101 8 [1,2,0,0,0,5,0,0,6,7,0,4] [] Required := by
  refine splitGap ?_ step23558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23559⟩, step23560⟩, step23561⟩, True.intro⟩, step23562⟩, step23563⟩, True.intro⟩, True.intro⟩, step23564⟩, True.intro⟩
  decide +kernel

end Pure13L101
