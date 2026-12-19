import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20154 : Forces 13 101 8 [4,1,0,0,0,0,0,2,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step20155 : Forces 13 101 8 [4,1,7,0,0,0,0,2,0,0,6,3] [] Required := by
  refine priced 10002 [(411,p 0x65931282a9a268c41852082902),(222,p 0x6593128269a268c41852082902),(126,p 0x6592d28268a268a41852082902),(159,p 0x6572928268a258a41852082902),(601,p 0x194c94a08a26922106),(32,p 0x194c94a089a5922106),(31,p 0x5494a489a294a)] ?_
  decide +kernel

theorem step20156 : Forces 13 101 8 [4,1,0,7,0,0,0,2,0,0,6,3] [] Required := by
  refine priced 10001 [(667,p 0x65931282a9a241482c518828c2),(666,p 0x65529282289a314824418820c2)] ?_
  decide +kernel

theorem step45741 : Forces 13 101 9 [4,1,0,0,7,0,0,2,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step45742 : Forces 13 101 9 [4,1,8,0,7,0,0,2,0,0,6,3] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step45743 : Forces 13 101 9 [4,1,0,8,7,0,0,2,0,0,6,3] [] Required := by
  refine priced 9998 [(119,p 0x32c9894154c8314418834618830c2),(833,p 0x32c9894134c831439882c518828c2),(119,p 0x32a92941144631431882c518828c2),(358,p 0x294a22318c)] ?_
  decide +kernel

theorem step157527 : Forces 13 101 11 [4,1,0,0,7,8,0,2,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step157528 : Forces 13 101 11 [4,1,10,0,7,8,0,2,0,0,6,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step157529 : Forces 13 101 11 [4,1,0,10,7,8,0,2,0,0,6,3] [] Required := by
  refine priced 9997 [(417,p 0x1964c4a0b92730939441c834618830c2),(416,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step157530 : Forces 13 101 11 [4,1,0,0,7,8,10,2,0,0,6,3] [] Required := by
  refine priced 9999 [(392,p 0x1964c4a0624e2d261292933c718838c2),(196,p 0x657252812938d1c318818c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step157531 : Forces 13 101 11 [4,1,0,0,7,8,0,2,10,0,6,3] [] Required := by
  refine priced 99 [(2,p 0x19314918a41724e612728f34618830c2),(5,p 0x19314918a41524e612728d2c518828c2),(3,p 0x19314918a41324e610728d2c518828c2),(1,p 0xe73891c318818c2)] ?_
  decide +kernel

theorem step240225 : Forces 13 101 12 [4,1,0,0,7,8,0,2,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step240226 : Forces 13 101 12 [4,1,11,0,7,8,0,2,0,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step240227 : Forces 13 101 12 [4,1,0,11,7,8,0,2,0,10,6,3] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step240228 : Forces 13 101 12 [4,1,0,0,7,8,11,2,0,10,6,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step240229 : Forces 13 101 12 [4,1,0,0,7,8,0,2,11,10,6,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step157532 : Forces 13 101 11 [4,1,0,0,7,8,0,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step240225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240226⟩, step240227⟩, True.intro⟩, True.intro⟩, step240228⟩, True.intro⟩, step240229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93815 : Forces 13 101 10 [4,1,0,0,7,8,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step157527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157528⟩, step157529⟩, True.intro⟩, True.intro⟩, step157530⟩, True.intro⟩, step157531⟩, step157532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45744 : Forces 13 101 9 [4,1,0,0,7,8,0,2,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step93815
  decide +kernel

theorem step45745 : Forces 13 101 9 [4,1,0,0,7,0,8,2,0,0,6,3] [] Required := by
  refine priced 9999 [(625,p 0x32c98940a49c99062912c518828c2),(208,p 0x32c98940a49c990628d2c518828c2),(417,p 0x194c94a088c628b1c318818c2),(417,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step45746 : Forces 13 101 9 [4,1,0,0,7,0,0,2,8,0,6,3] [] Required := by
  refine priced 28 [(1,p 0x32629231482a990628f2c518828c2),(1,p 0x326292314826990628f2c518828c2),(1,p 0x326292314826990628d2c518820c2)] ?_
  decide +kernel

theorem step157533 : Forces 13 101 11 [4,1,0,0,7,0,0,2,0,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step157534 : Forces 13 101 11 [4,1,10,0,7,0,0,2,0,8,6,3] [] Required := by
  refine priced 10003 [(233,p 0xc98941544831468c41862082902),(232,p 0xc98941544831468a41852082102),(233,p 0xc98941344831468a41852082102),(232,p 0x4c94a089e318a2c420c2104),(1163,p 0x99294113c63142908),(233,p 0x99294113463142908)] ?_
  decide +kernel

theorem step157535 : Forces 13 101 11 [4,1,0,10,7,0,0,2,0,8,6,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step157536 : Forces 13 101 11 [4,1,0,0,7,10,0,2,0,8,6,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step157537 : Forces 13 101 11 [4,1,0,0,7,0,10,2,0,8,6,3] [] Required := by
  refine priced 10002 [(222,p 0xc98940b49c99062912c518828c2),(222,p 0xc98940a49c99062912c518828c2),(223,p 0xc98940a49c890628d2c518828c2),(1333,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step157538 : Forces 13 101 11 [4,1,0,0,7,0,0,2,10,8,6,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step93816 : Forces 13 101 10 [4,1,0,0,7,0,0,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step157533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157534⟩, step157535⟩, True.intro⟩, step157536⟩, step157537⟩, True.intro⟩, step157538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45747 : Forces 13 101 9 [4,1,0,0,7,0,0,2,0,8,6,3] [] Required := by
  refine advance 10 12 ?_ step93816
  decide +kernel

theorem step20157 : Forces 13 101 8 [4,1,0,0,7,0,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step45741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45742⟩, step45743⟩, True.intro⟩, step45744⟩, step45745⟩, True.intro⟩, step45746⟩, step45747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45748 : Forces 13 101 9 [4,1,0,0,0,7,0,2,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45749 : Forces 13 101 9 [4,1,8,0,0,7,0,2,0,0,6,3] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157539 : Forces 13 101 11 [4,1,0,8,0,7,0,2,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157540 : Forces 13 101 11 [4,1,10,8,0,7,0,2,0,0,6,3] [] Required := by
  refine priced 10001 [(411,p 0x1964c4a0a92731118a40c51852882942),(222,p 0x1964c4a0992731118a40c51852882942),(126,p 0x1964b4a0990731118a40a51852882942),(159,p 0x195ca4a0990731114a40a51852882942),(601,p 0xca64a50448398314a),(32,p 0x32992940839c294a),(31,p 0xa92948839c294a)] ?_
  decide +kernel

theorem step157541 : Forces 13 101 11 [4,1,0,8,10,7,0,2,0,0,6,3] [] Required := by
  refine priced 9997 [(417,p 0x1964c4a0b92730939441c834618830c2),(416,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step157542 : Forces 13 101 11 [4,1,0,8,0,7,10,2,0,0,6,3] [] Required := by
  refine priced 10004 [(593,p 0x1964c4a0624e292622414834618828c2),(74,p 0x1964c4a0524e252622414834618828c2),(444,p 0x65325281a294824418820c2)] ?_
  decide +kernel

theorem step157543 : Forces 13 101 11 [4,1,0,8,0,7,0,2,10,0,6,3] [] Required := by
  refine priced 10000 [(208,p 0x19314918a41324e622394834618830c2),(417,p 0x19314918a41324e62239482c518828c2),(625,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step240230 : Forces 13 101 12 [4,1,0,8,0,7,0,2,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240231 : Forces 13 101 12 [4,1,11,8,0,7,0,2,0,10,6,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step240232 : Forces 13 101 12 [4,1,0,8,11,7,0,2,0,10,6,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step335743 : Forces 13 101 13 [4,1,0,8,0,7,11,2,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step335744 : Forces 13 101 13 [4,1,12,8,0,7,11,2,0,10,6,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step335745 : Forces 13 101 13 [4,1,0,8,12,7,11,2,0,10,6,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step335746 : Forces 13 101 13 [4,1,0,8,0,7,11,2,12,10,6,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step240233 : Forces 13 101 12 [4,1,0,8,0,7,11,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step335743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335744⟩, True.intro⟩, step335745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240234 : Forces 13 101 12 [4,1,0,8,0,7,0,2,11,10,6,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157544 : Forces 13 101 11 [4,1,0,8,0,7,0,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step240230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240231⟩, True.intro⟩, step240232⟩, True.intro⟩, step240233⟩, True.intro⟩, step240234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93817 : Forces 13 101 10 [4,1,0,8,0,7,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step157539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157540⟩, True.intro⟩, step157541⟩, True.intro⟩, step157542⟩, True.intro⟩, step157543⟩, step157544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45750 : Forces 13 101 9 [4,1,0,8,0,7,0,2,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step93817
  decide +kernel

theorem step157545 : Forces 13 101 11 [4,1,0,0,8,7,0,2,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step157546 : Forces 13 101 11 [4,1,10,0,8,7,0,2,0,0,6,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step157547 : Forces 13 101 11 [4,1,0,10,8,7,0,2,0,0,6,3] [] Required := by
  refine priced 9997 [(417,p 0x1964c4a0b92730939441c834618830c2),(416,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step157548 : Forces 13 101 11 [4,1,0,0,8,7,10,2,0,0,6,3] [] Required := by
  refine priced 9999 [(392,p 0x1964c4a0624e2d261292933c718838c2),(196,p 0x657252812938d1c318818c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step157549 : Forces 13 101 11 [4,1,0,0,8,7,0,2,10,0,6,3] [] Required := by
  refine priced 99 [(2,p 0x19314918a41724e612728f34618830c2),(5,p 0x19314918a41524e612728d2c518828c2),(3,p 0x19314918a41324e610728d2c518828c2),(1,p 0xe73891c318818c2)] ?_
  decide +kernel

theorem step240235 : Forces 13 101 12 [4,1,0,0,8,7,0,2,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step240236 : Forces 13 101 12 [4,1,11,0,8,7,0,2,0,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step240237 : Forces 13 101 12 [4,1,0,11,8,7,0,2,0,10,6,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step240238 : Forces 13 101 12 [4,1,0,0,8,7,11,2,0,10,6,3] [] Required := by
  refine priced 9999 [(476,p 0x64c4a05a4e25261292912c518828c2),(1905,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step240239 : Forces 13 101 12 [4,1,0,0,8,7,0,2,11,10,6,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step157550 : Forces 13 101 11 [4,1,0,0,8,7,0,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step240235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240236⟩, step240237⟩, True.intro⟩, True.intro⟩, step240238⟩, True.intro⟩, step240239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93818 : Forces 13 101 10 [4,1,0,0,8,7,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step157545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157546⟩, step157547⟩, True.intro⟩, True.intro⟩, step157548⟩, True.intro⟩, step157549⟩, step157550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45751 : Forces 13 101 9 [4,1,0,0,8,7,0,2,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step93818
  decide +kernel

theorem step45752 : Forces 13 101 9 [4,1,0,0,0,7,8,2,0,0,6,3] [] Required := by
  refine priced 9998 [(161,p 0x32c98940c49c5a4c4d134618828c2),(484,p 0x32c98940949c4a4c44f2c518828c2),(807,p 0xca64a5034b1c318818c2),(483,p 0xba64a502c91c318818c2),(968,p 0x2108)] ?_
  decide +kernel

theorem step45753 : Forces 13 101 9 [4,1,0,0,0,7,0,2,8,0,6,3] [] Required := by
  refine priced 9999 [(392,p 0x32629231482a51cc4cf34618830c2),(98,p 0x32629231482649cc44d34618830c2),(245,p 0x32629231482649cc3cd24418820c2),(343,p 0x32629229482649cc3cd24418820c2),(197,p 0x294a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step157551 : Forces 13 101 11 [4,1,0,0,0,7,0,2,0,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step157552 : Forces 13 101 11 [4,1,10,0,0,7,0,2,0,8,6,3] [] Required := by
  refine priced 9997 [(370,p 0xc98941524e62268a41852082102),(1111,p 0xa94941120e61a58841842082102),(741,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step240240 : Forces 13 101 12 [4,1,0,10,0,7,0,2,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240241 : Forces 13 101 12 [4,1,11,10,0,7,0,2,0,8,6,3] [] Required := by
  refine priced 9999 [(588,p 0xc98941320e61a2948),(2353,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step335747 : Forces 13 101 13 [4,1,0,10,11,7,0,2,0,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step335748 : Forces 13 101 13 [4,1,12,10,11,7,0,2,0,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step335749 : Forces 13 101 13 [4,1,0,10,11,7,12,2,0,8,6,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step335750 : Forces 13 101 13 [4,1,0,10,11,7,0,2,12,8,6,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step240242 : Forces 13 101 12 [4,1,0,10,11,7,0,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step335747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335748⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335749⟩, True.intro⟩, step335750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240243 : Forces 13 101 12 [4,1,0,10,0,7,11,2,0,8,6,3] [] Required := by
  refine priced 9999 [(476,p 0x64c4a0524e252622314824418820c2),(2381,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step240244 : Forces 13 101 12 [4,1,0,10,0,7,0,2,11,8,6,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157553 : Forces 13 101 11 [4,1,0,10,0,7,0,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step240240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240241⟩, True.intro⟩, step240242⟩, True.intro⟩, step240243⟩, True.intro⟩, step240244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157554 : Forces 13 101 11 [4,1,0,0,10,7,0,2,0,8,6,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step157555 : Forces 13 101 11 [4,1,0,0,0,7,10,2,0,8,6,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step157556 : Forces 13 101 11 [4,1,0,0,0,7,0,2,10,8,6,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93819 : Forces 13 101 10 [4,1,0,0,0,7,0,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step157551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157552⟩, step157553⟩, step157554⟩, True.intro⟩, step157555⟩, True.intro⟩, step157556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45754 : Forces 13 101 9 [4,1,0,0,0,7,0,2,0,8,6,3] [] Required := by
  refine advance 10 12 ?_ step93819
  decide +kernel

theorem step20158 : Forces 13 101 8 [4,1,0,0,0,7,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step45748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45749⟩, step45750⟩, step45751⟩, True.intro⟩, step45752⟩, True.intro⟩, step45753⟩, step45754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20159 : Forces 13 101 8 [4,1,0,0,0,0,7,2,0,0,6,3] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step20160 : Forces 13 101 8 [4,1,0,0,0,0,0,2,7,0,6,3] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step45755 : Forces 13 101 9 [4,1,0,0,0,0,0,2,0,7,6,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step45756 : Forces 13 101 9 [4,1,8,0,0,0,0,2,0,7,6,3] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157557 : Forces 13 101 11 [4,1,0,8,0,0,0,2,0,7,6,3] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step157558 : Forces 13 101 11 [4,1,10,8,0,0,0,2,0,7,6,3] [] Required := by
  refine priced 1 [(1,p 0x94a479a294a)] ?_
  decide +kernel

theorem step157559 : Forces 13 101 11 [4,1,0,8,10,0,0,2,0,7,6,3] [] Required := by
  refine priced 10001 [(398,p 0xc9894154c8314418834618828c2),(50,p 0xc989415448314418834618828c2),(448,p 0xc98941544831441882c518828c2),(49,p 0xc98941344831431882c518828c2),(100,p 0x4c94a089e318a24418820c2)] ?_
  decide +kernel

theorem step240245 : Forces 13 101 12 [4,1,0,8,0,10,0,2,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240246 : Forces 13 101 12 [4,1,11,8,0,10,0,2,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step335751 : Forces 13 101 13 [4,1,0,8,11,10,0,2,0,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step335752 : Forces 13 101 13 [4,1,12,8,11,10,0,2,0,7,6,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443414 : Forces 13 101 16 [4,1,0,8,11,10,12,2,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443415 : Forces 13 101 16 [4,1,15,8,11,10,12,2,0,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443416 : Forces 13 101 16 [4,1,0,8,11,10,12,2,15,7,6,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step429596 : Forces 13 101 15 [4,1,0,8,11,10,12,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step443414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397185 : Forces 13 101 14 [4,1,0,8,11,10,12,2,0,7,6,3] [] Required := by
  refine advance 6 8 ?_ step429596
  decide +kernel

theorem step335753 : Forces 13 101 13 [4,1,0,8,11,10,12,2,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step397185
  decide +kernel

theorem step335754 : Forces 13 101 13 [4,1,0,8,11,10,0,2,12,7,6,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step240247 : Forces 13 101 12 [4,1,0,8,11,10,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step335751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335753⟩, True.intro⟩, step335754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240248 : Forces 13 101 12 [4,1,0,8,0,10,11,2,0,7,6,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step240249 : Forces 13 101 12 [4,1,0,8,0,10,0,2,11,7,6,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step157560 : Forces 13 101 11 [4,1,0,8,0,10,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step240245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240246⟩, True.intro⟩, step240247⟩, True.intro⟩, step240248⟩, True.intro⟩, step240249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157561 : Forces 13 101 11 [4,1,0,8,0,0,10,2,0,7,6,3] [] Required := by
  refine priced 10002 [(667,p 0xc98940b49c9a241482c518828c2),(666,p 0x5494a089a294824418818c2),(334,p 0xd14a50e18c4),(333,p 0x1a294a)] ?_
  decide +kernel

theorem step157562 : Forces 13 101 11 [4,1,0,8,0,0,0,2,10,7,6,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step93820 : Forces 13 101 10 [4,1,0,8,0,0,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step157557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157558⟩, True.intro⟩, step157559⟩, step157560⟩, step157561⟩, True.intro⟩, step157562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45757 : Forces 13 101 9 [4,1,0,8,0,0,0,2,0,7,6,3] [] Required := by
  refine advance 10 12 ?_ step93820
  decide +kernel

theorem step157563 : Forces 13 101 11 [4,1,0,0,8,0,0,2,0,7,6,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step157564 : Forces 13 101 11 [4,1,10,0,8,0,0,2,0,7,6,3] [] Required := by
  refine priced 10003 [(233,p 0xc98941544831468c41862082902),(232,p 0xc98941544831468a41852082102),(233,p 0xc98941344831468a41852082102),(232,p 0x4c94a089e318a2c420c2104),(1163,p 0x99294113c63142908),(233,p 0x99294113463142908)] ?_
  decide +kernel

theorem step157565 : Forces 13 101 11 [4,1,0,10,8,0,0,2,0,7,6,3] [] Required := by
  refine priced 10001 [(398,p 0xc9894154c8314418834618828c2),(50,p 0xc989415448314418834618828c2),(448,p 0xc98941544831441882c518828c2),(49,p 0xc98941344831431882c518828c2),(100,p 0x4c94a089e318a24418820c2)] ?_
  decide +kernel

theorem step240250 : Forces 13 101 12 [4,1,0,0,8,10,0,2,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step240251 : Forces 13 101 12 [4,1,11,0,8,10,0,2,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step335755 : Forces 13 101 13 [4,1,0,11,8,10,0,2,0,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step335756 : Forces 13 101 13 [4,1,12,11,8,10,0,2,0,7,6,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443417 : Forces 13 101 16 [4,1,0,11,8,10,12,2,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443418 : Forces 13 101 16 [4,1,15,11,8,10,12,2,0,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443419 : Forces 13 101 16 [4,1,0,11,8,10,12,2,15,7,6,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step429597 : Forces 13 101 15 [4,1,0,11,8,10,12,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step443417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397186 : Forces 13 101 14 [4,1,0,11,8,10,12,2,0,7,6,3] [] Required := by
  refine advance 6 8 ?_ step429597
  decide +kernel

theorem step335757 : Forces 13 101 13 [4,1,0,11,8,10,12,2,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step397186
  decide +kernel

theorem step335758 : Forces 13 101 13 [4,1,0,11,8,10,0,2,12,7,6,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step240252 : Forces 13 101 12 [4,1,0,11,8,10,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step335755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335757⟩, True.intro⟩, step335758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240253 : Forces 13 101 12 [4,1,0,0,8,10,11,2,0,7,6,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step240254 : Forces 13 101 12 [4,1,0,0,8,10,0,2,11,7,6,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step157566 : Forces 13 101 11 [4,1,0,0,8,10,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step240250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240251⟩, step240252⟩, True.intro⟩, True.intro⟩, step240253⟩, True.intro⟩, step240254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157567 : Forces 13 101 11 [4,1,0,0,8,0,10,2,0,7,6,3] [] Required := by
  refine priced 10002 [(222,p 0xc98940b49c99062912c518828c2),(222,p 0xc98940a49c99062912c518828c2),(223,p 0xc98940a49c890628d2c518828c2),(1333,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step157568 : Forces 13 101 11 [4,1,0,0,8,0,0,2,10,7,6,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step93821 : Forces 13 101 10 [4,1,0,0,8,0,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step157563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157564⟩, step157565⟩, True.intro⟩, step157566⟩, step157567⟩, True.intro⟩, step157568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45758 : Forces 13 101 9 [4,1,0,0,8,0,0,2,0,7,6,3] [] Required := by
  refine advance 10 12 ?_ step93821
  decide +kernel

theorem step157569 : Forces 13 101 11 [4,1,0,0,0,8,0,2,0,7,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step157570 : Forces 13 101 11 [4,1,10,0,0,8,0,2,0,7,6,3] [] Required := by
  refine priced 9997 [(370,p 0xc98941524e62268a41852082102),(1111,p 0xa94941120e61a58841842082102),(741,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step240255 : Forces 13 101 12 [4,1,0,10,0,8,0,2,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240256 : Forces 13 101 12 [4,1,11,10,0,8,0,2,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step335759 : Forces 13 101 13 [4,1,0,10,11,8,0,2,0,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step335760 : Forces 13 101 13 [4,1,12,10,11,8,0,2,0,7,6,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443420 : Forces 13 101 16 [4,1,0,10,11,8,12,2,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443421 : Forces 13 101 16 [4,1,15,10,11,8,12,2,0,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443422 : Forces 13 101 16 [4,1,0,10,11,8,12,2,15,7,6,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step429598 : Forces 13 101 15 [4,1,0,10,11,8,12,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step443420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397187 : Forces 13 101 14 [4,1,0,10,11,8,12,2,0,7,6,3] [] Required := by
  refine advance 6 8 ?_ step429598
  decide +kernel

theorem step335761 : Forces 13 101 13 [4,1,0,10,11,8,12,2,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step397187
  decide +kernel

theorem step335762 : Forces 13 101 13 [4,1,0,10,11,8,0,2,12,7,6,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step240257 : Forces 13 101 12 [4,1,0,10,11,8,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step335759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335760⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335761⟩, True.intro⟩, step335762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240258 : Forces 13 101 12 [4,1,0,10,0,8,11,2,0,7,6,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step240259 : Forces 13 101 12 [4,1,0,10,0,8,0,2,11,7,6,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step157571 : Forces 13 101 11 [4,1,0,10,0,8,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step240255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240256⟩, True.intro⟩, step240257⟩, True.intro⟩, step240258⟩, True.intro⟩, step240259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240260 : Forces 13 101 12 [4,1,0,0,10,8,0,2,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step240261 : Forces 13 101 12 [4,1,11,0,10,8,0,2,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step335763 : Forces 13 101 13 [4,1,0,11,10,8,0,2,0,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step335764 : Forces 13 101 13 [4,1,12,11,10,8,0,2,0,7,6,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step335765 : Forces 13 101 13 [4,1,0,11,10,8,12,2,0,7,6,3] [] Required := by
  refine priced 9999 [(588,p 0xc98940a49c4a4c2c518820c2),(1765,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step335766 : Forces 13 101 13 [4,1,0,11,10,8,0,2,12,7,6,3] [] Required := by
  refine collision 3 5 7 10 21 ?_
  decide +kernel

theorem step240262 : Forces 13 101 12 [4,1,0,11,10,8,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step335763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335765⟩, True.intro⟩, step335766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240263 : Forces 13 101 12 [4,1,0,0,10,8,11,2,0,7,6,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step240264 : Forces 13 101 12 [4,1,0,0,10,8,0,2,11,7,6,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step157572 : Forces 13 101 11 [4,1,0,0,10,8,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step240260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240261⟩, step240262⟩, True.intro⟩, True.intro⟩, step240263⟩, True.intro⟩, step240264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157573 : Forces 13 101 11 [4,1,0,0,0,8,10,2,0,7,6,3] [] Required := by
  refine priced 10000 [(3333,p 0x2a4a503491c318818c2),(3334,p 0x162108),(3333,p 0x2108)] ?_
  decide +kernel

theorem step157574 : Forces 13 101 11 [4,1,0,0,0,8,0,2,10,7,6,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93822 : Forces 13 101 10 [4,1,0,0,0,8,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step157569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157570⟩, step157571⟩, step157572⟩, True.intro⟩, step157573⟩, True.intro⟩, step157574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45759 : Forces 13 101 9 [4,1,0,0,0,8,0,2,0,7,6,3] [] Required := by
  refine advance 10 12 ?_ step93822
  decide +kernel

theorem step45760 : Forces 13 101 9 [4,1,0,0,0,0,8,2,0,7,6,3] [] Required := by
  refine priced 9998 [(714,p 0x1931281893954512c518828c2),(1786,p 0x69648e18c4),(357,p 0x63182108)] ?_
  decide +kernel

theorem step45761 : Forces 13 101 9 [4,1,0,0,0,0,0,2,8,7,6,3] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step20161 : Forces 13 101 8 [4,1,0,0,0,0,0,2,0,7,6,3] [] Required := by
  refine splitGap ?_ step45755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45756⟩, step45757⟩, step45758⟩, step45759⟩, step45760⟩, True.intro⟩, step45761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9084 : Forces 13 101 7 [4,1,0,0,0,0,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step20154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20155⟩, step20156⟩, step20157⟩, step20158⟩, step20159⟩, True.intro⟩, step20160⟩, step20161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1042 : Forces 13 101 5 [0,1,4,0,0,0,0,2,0,0,0,3] [] Required := by
  refine priced 101 [(2,p 0x32cb2625055344d18830c410b),(3,p 0x32cb2625055344d18830a4109),(2,p 0x32cb262504d344d18830a4109),(4,p 0x32ca64a504d13cb1483084107),(1,p 0x1965325282289a4884187),(6,p 0x1965325282269a4884187),(1,p 0x16b583)] ?_
  decide +kernel

theorem step1043 : Forces 13 101 5 [0,1,0,4,0,0,0,2,0,0,0,3] [] Required := by
  refine priced 10001 [(623,p 0x32cb262505d344829068a310b),(32,p 0x32cb262504d134629068a3109),(64,p 0x32cb262504d13462904883109),(32,p 0x32cb25a504513462904883109),(479,p 0x32caa4a504513462904883109),(16,p 0x32629418c6083185),(64,p 0x19294a0c6305)] ?_
  decide +kernel

theorem step1044 : Forces 13 101 5 [0,1,0,0,4,0,0,2,0,0,0,3] [] Required := by
  refine priced 9999 [(127,p 0x32cb2625065324c52268c310b),(126,p 0x32cb2625065324c52268a310b),(127,p 0x32cb2625055324c52268a310b),(379,p 0x32cb262504d120c51a68a310b),(760,p 0x32ca64a5044f18c5163863107),(190,p 0x18b583)] ?_
  decide +kernel

theorem step1045 : Forces 13 101 5 [0,1,0,0,0,4,0,2,0,0,0,3] [] Required := by
  refine priced 10001 [(455,p 0x32cb2625054a3988a268c310d),(170,p 0x32cb262504c939889a68c3109),(170,p 0x32cb262504c939889a4883109),(228,p 0x32caa4a504483986924883107),(227,p 0x32ca64a504483986923863107),(341,p 0xc94a505),(1136,p 0x16b585)] ?_
  decide +kernel

theorem step1046 : Forces 13 101 5 [0,1,0,0,0,0,4,2,0,0,0,3] [] Required := by
  refine priced 9999 [(97,p 0x32cb262503127269a258a310b),(419,p 0x32cb262503127228a258a310b),(129,p 0x32cae52502927227964883109),(903,p 0x32ca64a502527227964883107),(33,p 0x64c5285923863105),(32,p 0x64c5285884205),(32,p 0x316b0a5285)] ?_
  decide +kernel

theorem step1047 : Forces 13 101 5 [0,1,0,0,0,0,0,2,4,0,0,3] [] Required := by
  refine priced 10001 [(435,p 0x32c98a48c520aa699e68c310b),(217,p 0x32c98a48a5209a679a58a3109),(218,p 0x32c98a48a5209a679a4883109),(434,p 0x1964c52499e7964883107),(1305,p 0x16b585),(2174,p 0x3)] ?_
  decide +kernel

theorem step1048 : Forces 13 101 5 [0,1,0,0,0,0,0,2,0,4,0,3] [] Required := by
  refine priced 10000 [(588,p 0x3262d464c4a0aa289e58a3109),(588,p 0x3262d45ca4a08a279a4883109),(589,p 0xc98b50a4a489e6963863107),(3529,p 0x3)] ?_
  decide +kernel

theorem step1049 : Forces 13 101 5 [0,1,0,0,0,0,0,2,0,0,4,3] [] Required := by
  refine priced 10002 [(286,p 0x1964c4a0ba68a268c310b),(285,p 0x1964c4a09a689a58a3109),(286,p 0x1964c4a09a289a58a3109),(286,p 0x194c94a08a26964883107),(286,p 0x194c94a08a26963863107)] ?_
  decide +kernel

theorem step28 : Forces 13 101 3 [0,1,0,0,0,0,0,0,2,0,0,0] [] Required := by
  refine priced 10001 [(435,p 0x19659314932aa699e68c310b),(217,p 0x1965931492a9a679a58a3109),(218,p 0x1965931492a9a679a4883109),(434,p 0x1965931492699e7964883107),(1305,p 0xc96b585),(2174,p 0x18c603)] ?_
  decide +kernel

theorem step29 : Forces 13 101 3 [0,1,0,0,0,0,0,0,0,2,0,0] [] Required := by
  refine priced 10000 [(588,p 0x1964c5a8cb2aa289e58a3109),(588,p 0x1964c5a8baa8a279a4883109),(589,p 0x1964c5a8aa289e6963863107),(3529,p 0x18c603)] ?_
  decide +kernel

theorem step236 : Forces 13 101 4 [0,1,0,0,0,0,0,0,0,0,2,0] [3] Required := by
  refine priced 18 [(1,p 0x19318b32cb29a689e58a310b),(1,p 0x19318b32ca69a279a4883109),(1,p 0x19318b329a689e6963863107),(6,p 0x18c603)] ?_
  decide +kernel

theorem step3428 : Forces 13 101 6 [3,1,0,0,0,0,0,0,0,0,2,0] [5] Required := by
  refine priced 18 [(1,p 0xc98c5996594d344f2c518828c2),(1,p 0xc98c5996534d13cd24418820c2),(1,p 0xc98c5994d344f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step3429 : Forces 13 101 6 [3,1,5,0,0,0,0,0,0,0,2,0] [] Required := by
  refine priced 10001 [(35,p 0x64c62ccb2ba69a278c41862083102),(528,p 0x64c62ccb2ba689e58a41852082902),(176,p 0x64c62ccae9a689a48841842082102),(529,p 0x64c62ccaa9a289a48841842082102),(176,p 0x19318b2e9a679e6922106),(528,p 0x19318b2e9a279e6922106),(915,p 0x64c62caa689e69a2108),(176,p 0x64c62caa689e6962108),(1022,p 0xc98c59344739c294a)] ?_
  decide +kernel

theorem step3430 : Forces 13 101 6 [3,1,0,5,0,0,0,0,0,0,2,0] [] Required := by
  refine priced 10004 [(455,p 0x64c62ccb2caa9a241482c518828c2),(227,p 0x64c62ccb2aa689e39482c518820c2),(227,p 0x64c62ccb2aa689e394824418820c2),(455,p 0x64c62ccae9a289a314824418820c2),(2727,p 0x6318)] ?_
  decide +kernel

theorem step3431 : Forces 13 101 6 [3,1,0,0,5,0,0,0,0,0,2,0] [] Required := by
  refine priced 10002 [(286,p 0x64c62ccb2cae992628f34618828c2),(285,p 0x64c62ccb2ba6890628f2c518828c2),(286,p 0x64c62ccb2ba6890628d2c518828c2),(572,p 0x64c62ccaa9a278e628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
