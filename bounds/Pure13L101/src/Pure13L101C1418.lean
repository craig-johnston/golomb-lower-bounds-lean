import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40006 : Forces 13 101 9 [1,4,0,0,0,6,0,0,3,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca649cc44f2c518828c2),(1,p 0xc98b50c5a49a641cc3cd24418820c2),(1,p 0x64c5a89a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step40007 : Forces 13 101 9 [1,4,8,0,0,6,0,0,3,7,0,2] [] Required := by
  refine priced 9999 [(289,p 0x64c5a862d265528e62678c41862083102),(166,p 0x64c5a862d255320e61e68a41842082102),(578,p 0x64c5a862d255320e61e68841842082102),(165,p 0x64c5a862d25531ce61e68841842082102),(331,p 0x64c5a85ad24cf1ce61a2108),(289,p 0x62d644f1ce61a2108)] ?_
  decide +kernel

theorem step40008 : Forces 13 101 9 [1,4,0,8,0,6,0,0,3,7,0,2] [] Required := by
  refine priced 10005 [(313,p 0x64c5a862d265528e622394834518828c2),(312,p 0x64c5a862d255320e61e394824418820c2),(625,p 0x64c5a862d25531ce61e314824418820c2),(313,p 0x64c5a862d25511ce61e314824318818c2)] ?_
  decide +kernel

theorem step83361 : Forces 13 101 10 [1,4,0,0,8,6,0,0,3,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step83362 : Forces 13 101 10 [1,4,9,0,8,6,0,0,3,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step83363 : Forces 13 101 10 [1,4,0,9,8,6,0,0,3,7,0,2] [] Required := by
  refine priced 10002 [(588,p 0x3262d4316932a94730939439c834618830c2),(294,p 0x19316a18b49544739839ca24318818c2),(589,p 0x19316a18b4933c739839ca1c318818c2)] ?_
  decide +kernel

theorem step222326 : Forces 13 101 12 [1,4,0,0,8,6,9,0,3,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step222327 : Forces 13 101 12 [1,4,11,0,8,6,9,0,3,7,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step315648 : Forces 13 101 13 [1,4,0,11,8,6,9,0,3,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step315649 : Forces 13 101 13 [1,4,12,11,8,6,9,0,3,7,0,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step315650 : Forces 13 101 13 [1,4,0,11,8,6,9,12,3,7,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step315651 : Forces 13 101 13 [1,4,0,11,8,6,9,0,3,7,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step222328 : Forces 13 101 12 [1,4,0,11,8,6,9,0,3,7,0,2] [] Required := by
  refine splitGap ?_ step315648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315650⟩, True.intro⟩, True.intro⟩, step315651⟩, True.intro⟩
  decide +kernel

theorem step222329 : Forces 13 101 12 [1,4,0,0,8,6,9,11,3,7,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step222330 : Forces 13 101 12 [1,4,0,0,8,6,9,0,3,7,11,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step144223 : Forces 13 101 11 [1,4,0,0,8,6,9,0,3,7,0,2] [] Required := by
  refine splitGap ?_ step222326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222327⟩, step222328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222329⟩, True.intro⟩, True.intro⟩, step222330⟩, True.intro⟩
  decide +kernel

theorem step83364 : Forces 13 101 10 [1,4,0,0,8,6,9,0,3,7,0,2] [] Required := by
  refine advance 8 10 ?_ step144223
  decide +kernel

theorem step83365 : Forces 13 101 10 [1,4,0,0,8,6,0,9,3,7,0,2] [] Required := by
  refine priced 9999 [(444,p 0x3262d4316918b41524e610728d34618830c2),(667,p 0x3262d4316918b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step83366 : Forces 13 101 10 [1,4,0,0,8,6,0,0,3,7,9,2] [] Required := by
  refine priced 9999 [(476,p 0x55320e60e728d1c318818c2),(1429,p 0x54f1ce60e728d1c318818c2),(1428,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step40009 : Forces 13 101 9 [1,4,0,0,8,6,0,0,3,7,0,2] [] Required := by
  refine splitGap ?_ step83361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83362⟩, step83363⟩, True.intro⟩, True.intro⟩, step83364⟩, step83365⟩, True.intro⟩, True.intro⟩, step83366⟩, True.intro⟩
  decide +kernel

theorem step83367 : Forces 13 101 10 [1,4,0,0,0,6,8,0,3,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step83368 : Forces 13 101 10 [1,4,9,0,0,6,8,0,3,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step83369 : Forces 13 101 10 [1,4,0,9,0,6,8,0,3,7,0,2] [] Required := by
  refine priced 10002 [(517,p 0x3262d431692a520e25061e39482c418820c2),(173,p 0x3262d431692a4a0e21061e39482c418820c2),(517,p 0x3262d431692a4a0e21061e394824418820c2),(345,p 0x3262d43169264a0e21061e314824418820c2),(345,p 0xc5ac294a)] ?_
  decide +kernel

theorem step222331 : Forces 13 101 12 [1,4,0,0,9,6,8,0,3,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step222332 : Forces 13 101 12 [1,4,11,0,9,6,8,0,3,7,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step222333 : Forces 13 101 12 [1,4,0,11,9,6,8,0,3,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step222334 : Forces 13 101 12 [1,4,0,0,9,6,8,11,3,7,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step222335 : Forces 13 101 12 [1,4,0,0,9,6,8,0,3,7,11,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step144224 : Forces 13 101 11 [1,4,0,0,9,6,8,0,3,7,0,2] [] Required := by
  refine splitGap ?_ step222331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222332⟩, step222333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222334⟩, True.intro⟩, True.intro⟩, step222335⟩, True.intro⟩
  decide +kernel

theorem step83370 : Forces 13 101 10 [1,4,0,0,9,6,8,0,3,7,0,2] [] Required := by
  refine advance 8 10 ?_ step144224
  decide +kernel

theorem step83371 : Forces 13 101 10 [1,4,0,0,0,6,8,9,3,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step83372 : Forces 13 101 10 [1,4,0,0,0,6,8,0,3,7,9,2] [] Required := by
  refine priced 10000 [(556,p 0x54941c4a0c3cd24418820c2),(555,p 0x4c941c420c3cd24418820c2),(1111,p 0x26420e34b1c318818c2),(1111,p 0x162108)] ?_
  decide +kernel

theorem step40010 : Forces 13 101 9 [1,4,0,0,0,6,8,0,3,7,0,2] [] Required := by
  refine splitGap ?_ step83367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83368⟩, step83369⟩, step83370⟩, True.intro⟩, True.intro⟩, step83371⟩, True.intro⟩, True.intro⟩, step83372⟩, True.intro⟩
  decide +kernel

theorem step40011 : Forces 13 101 9 [1,4,0,0,0,6,0,8,3,7,0,2] [] Required := by
  refine priced 10001 [(104,p 0x64c5a862d231682a51cc4cd34518828c2),(313,p 0x64c5a862d231682a49cc44d34518828c2),(104,p 0x64c5a862d231682a49cc44d2c418820c2),(729,p 0x64c5a862d231682649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step40012 : Forces 13 101 9 [1,4,0,0,0,6,0,0,3,7,8,2] [] Required := by
  refine collision 8 10 10 12 10 ?_
  decide +kernel

theorem step18018 : Forces 13 101 8 [1,4,0,0,0,6,0,0,3,7,0,2] [] Required := by
  refine splitGap ?_ step40006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40007⟩, step40008⟩, step40009⟩, True.intro⟩, step40010⟩, step40011⟩, True.intro⟩, True.intro⟩, step40012⟩, True.intro⟩
  decide +kernel

theorem step40013 : Forces 13 101 9 [1,4,0,0,0,6,0,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step144225 : Forces 13 101 11 [1,4,8,0,0,6,0,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step222336 : Forces 13 101 12 [1,4,8,10,0,6,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step222337 : Forces 13 101 12 [1,4,8,10,11,6,0,0,3,0,7,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step422933 : Forces 13 101 15 [1,4,8,10,0,6,11,0,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step440551 : Forces 13 101 16 [1,4,8,10,14,6,11,0,3,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440552 : Forces 13 101 16 [1,4,8,10,14,6,11,15,3,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step440553 : Forces 13 101 16 [1,4,8,10,14,6,11,0,3,15,7,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step422934 : Forces 13 101 15 [1,4,8,10,14,6,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step440551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440552⟩, True.intro⟩, step440553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422935 : Forces 13 101 15 [1,4,8,10,0,6,11,14,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step422936 : Forces 13 101 15 [1,4,8,10,0,6,11,0,3,14,7,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step385618 : Forces 13 101 14 [1,4,8,10,0,6,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step422933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422934⟩, True.intro⟩, True.intro⟩, step422935⟩, True.intro⟩, step422936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315652 : Forces 13 101 13 [1,4,8,10,0,6,11,0,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step385618
  decide +kernel

theorem step222338 : Forces 13 101 12 [1,4,8,10,0,6,11,0,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step315652
  decide +kernel

theorem step440554 : Forces 13 101 16 [1,4,8,10,0,6,0,11,3,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step440555 : Forces 13 101 16 [1,4,8,10,15,6,0,11,3,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step447883 : Forces 13 101 17 [1,4,8,10,0,6,15,11,3,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step447884 : Forces 13 101 17 [1,4,8,10,16,6,15,11,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step447885 : Forces 13 101 17 [1,4,8,10,0,6,15,11,3,16,7,2] [] Required := by
  refine collision 0 4 9 11 23 ?_
  decide +kernel

theorem step440556 : Forces 13 101 16 [1,4,8,10,0,6,15,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step447883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440557 : Forces 13 101 16 [1,4,8,10,0,6,0,11,3,15,7,2] [] Required := by
  refine collision 1 4 9 11 22 ?_
  decide +kernel

theorem step422937 : Forces 13 101 15 [1,4,8,10,0,6,0,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step440554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440555⟩, True.intro⟩, step440556⟩, True.intro⟩, True.intro⟩, step440557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385619 : Forces 13 101 14 [1,4,8,10,0,6,0,11,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step422937
  decide +kernel

theorem step315653 : Forces 13 101 13 [1,4,8,10,0,6,0,11,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step385619
  decide +kernel

theorem step222339 : Forces 13 101 12 [1,4,8,10,0,6,0,11,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step315653
  decide +kernel

theorem step222340 : Forces 13 101 12 [1,4,8,10,0,6,0,0,3,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step144226 : Forces 13 101 11 [1,4,8,10,0,6,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222337⟩, True.intro⟩, step222338⟩, step222339⟩, True.intro⟩, step222340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222341 : Forces 13 101 12 [1,4,8,0,10,6,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step222342 : Forces 13 101 12 [1,4,8,11,10,6,0,0,3,0,7,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step422938 : Forces 13 101 15 [1,4,8,0,10,6,11,0,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step422939 : Forces 13 101 15 [1,4,8,14,10,6,11,0,3,0,7,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step422940 : Forces 13 101 15 [1,4,8,0,10,6,11,14,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step422941 : Forces 13 101 15 [1,4,8,0,10,6,11,0,3,14,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step385620 : Forces 13 101 14 [1,4,8,0,10,6,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step422938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422939⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422940⟩, True.intro⟩, step422941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315654 : Forces 13 101 13 [1,4,8,0,10,6,11,0,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step385620
  decide +kernel

theorem step222343 : Forces 13 101 12 [1,4,8,0,10,6,11,0,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step315654
  decide +kernel

theorem step222344 : Forces 13 101 12 [1,4,8,0,10,6,0,11,3,0,7,2] [] Required := by
  refine priced 2 [(1,p 0xa94a48739c2108),(1,p 0x739c2108)] ?_
  decide +kernel

theorem step222345 : Forces 13 101 12 [1,4,8,0,10,6,0,0,3,11,7,2] [] Required := by
  refine priced 10001 [(667,p 0x1544739868a41842082102),(2000,p 0x134473982908),(666,p 0x133c73982908)] ?_
  decide +kernel

theorem step144227 : Forces 13 101 11 [1,4,8,0,10,6,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222342⟩, True.intro⟩, True.intro⟩, step222343⟩, step222344⟩, True.intro⟩, step222345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222346 : Forces 13 101 12 [1,4,8,0,0,6,10,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step422942 : Forces 13 101 15 [1,4,8,11,0,6,10,0,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step440558 : Forces 13 101 16 [1,4,8,11,14,6,10,0,3,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440559 : Forces 13 101 16 [1,4,8,11,14,6,10,15,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step440560 : Forces 13 101 16 [1,4,8,11,14,6,10,0,3,15,7,2] [] Required := by
  refine collision 0 4 9 12 24 ?_
  decide +kernel

theorem step422943 : Forces 13 101 15 [1,4,8,11,14,6,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step440558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440559⟩, True.intro⟩, step440560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422944 : Forces 13 101 15 [1,4,8,11,0,6,10,14,3,0,7,2] [] Required := by
  refine collision 0 4 6 8 24 ?_
  decide +kernel

theorem step422945 : Forces 13 101 15 [1,4,8,11,0,6,10,0,3,14,7,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step385621 : Forces 13 101 14 [1,4,8,11,0,6,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step422942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422943⟩, True.intro⟩, True.intro⟩, step422944⟩, True.intro⟩, step422945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315655 : Forces 13 101 13 [1,4,8,11,0,6,10,0,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step385621
  decide +kernel

theorem step222347 : Forces 13 101 12 [1,4,8,11,0,6,10,0,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step315655
  decide +kernel

theorem step422946 : Forces 13 101 15 [1,4,8,0,11,6,10,0,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step422947 : Forces 13 101 15 [1,4,8,14,11,6,10,0,3,0,7,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step422948 : Forces 13 101 15 [1,4,8,0,11,6,10,14,3,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step422949 : Forces 13 101 15 [1,4,8,0,11,6,10,0,3,14,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step385622 : Forces 13 101 14 [1,4,8,0,11,6,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step422946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422948⟩, True.intro⟩, step422949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315656 : Forces 13 101 13 [1,4,8,0,11,6,10,0,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step385622
  decide +kernel

theorem step222348 : Forces 13 101 12 [1,4,8,0,11,6,10,0,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step315656
  decide +kernel

theorem step222349 : Forces 13 101 12 [1,4,8,0,0,6,10,11,3,0,7,2] [] Required := by
  refine priced 10000 [(10000,p 0x294a162108)] ?_
  decide +kernel

theorem step222350 : Forces 13 101 12 [1,4,8,0,0,6,10,0,3,11,7,2] [] Required := by
  refine priced 2 [(1,p 0x94206922106)] ?_
  decide +kernel

theorem step144228 : Forces 13 101 11 [1,4,8,0,0,6,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222347⟩, step222348⟩, True.intro⟩, True.intro⟩, step222349⟩, True.intro⟩, step222350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144229 : Forces 13 101 11 [1,4,8,0,0,6,0,10,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step144230 : Forces 13 101 11 [1,4,8,0,0,6,0,0,3,10,7,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step83373 : Forces 13 101 10 [1,4,8,0,0,6,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144226⟩, step144227⟩, True.intro⟩, step144228⟩, step144229⟩, True.intro⟩, step144230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40014 : Forces 13 101 9 [1,4,8,0,0,6,0,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83373
  decide +kernel

theorem step144231 : Forces 13 101 11 [1,4,0,8,0,6,0,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step222351 : Forces 13 101 12 [1,4,10,8,0,6,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step222352 : Forces 13 101 12 [1,4,10,8,11,6,0,0,3,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step315657 : Forces 13 101 13 [1,4,10,8,0,6,11,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step315658 : Forces 13 101 13 [1,4,10,8,12,6,11,0,3,0,7,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step315659 : Forces 13 101 13 [1,4,10,8,0,6,11,12,3,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step315660 : Forces 13 101 13 [1,4,10,8,0,6,11,0,3,12,7,2] [] Required := by
  refine collision 1 4 8 11 22 ?_
  decide +kernel

theorem step222353 : Forces 13 101 12 [1,4,10,8,0,6,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315658⟩, True.intro⟩, True.intro⟩, step315659⟩, True.intro⟩, step315660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222354 : Forces 13 101 12 [1,4,10,8,0,6,0,11,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step222355 : Forces 13 101 12 [1,4,10,8,0,6,0,0,3,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step144232 : Forces 13 101 11 [1,4,10,8,0,6,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222352⟩, True.intro⟩, step222353⟩, step222354⟩, True.intro⟩, step222355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222356 : Forces 13 101 12 [1,4,0,8,10,6,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step222357 : Forces 13 101 12 [1,4,11,8,10,6,0,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step315661 : Forces 13 101 13 [1,4,0,8,10,6,11,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315662 : Forces 13 101 13 [1,4,12,8,10,6,11,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step385623 : Forces 13 101 14 [1,4,0,8,10,6,11,12,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385624 : Forces 13 101 14 [1,4,13,8,10,6,11,12,3,0,7,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step385625 : Forces 13 101 14 [1,4,0,8,10,6,11,12,3,13,7,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step315663 : Forces 13 101 13 [1,4,0,8,10,6,11,12,3,0,7,2] [] Required := by
  refine splitGap ?_ step385623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315664 : Forces 13 101 13 [1,4,0,8,10,6,11,0,3,12,7,2] [] Required := by
  refine collision 3 6 8 12 24 ?_
  decide +kernel

theorem step222358 : Forces 13 101 12 [1,4,0,8,10,6,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315663⟩, True.intro⟩, step315664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315665 : Forces 13 101 13 [1,4,0,8,10,6,0,11,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step315666 : Forces 13 101 13 [1,4,12,8,10,6,0,11,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step315667 : Forces 13 101 13 [1,4,0,8,10,6,12,11,3,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step315668 : Forces 13 101 13 [1,4,0,8,10,6,0,11,3,12,7,2] [] Required := by
  refine collision 3 6 8 12 24 ?_
  decide +kernel

theorem step222359 : Forces 13 101 12 [1,4,0,8,10,6,0,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step315665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315667⟩, True.intro⟩, True.intro⟩, step315668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222360 : Forces 13 101 12 [1,4,0,8,10,6,0,0,3,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step144233 : Forces 13 101 11 [1,4,0,8,10,6,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222358⟩, step222359⟩, True.intro⟩, step222360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222361 : Forces 13 101 12 [1,4,0,8,0,6,10,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step222362 : Forces 13 101 12 [1,4,11,8,0,6,10,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step315669 : Forces 13 101 13 [1,4,0,8,11,6,10,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315670 : Forces 13 101 13 [1,4,12,8,11,6,10,0,3,0,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step315671 : Forces 13 101 13 [1,4,0,8,11,6,10,12,3,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step315672 : Forces 13 101 13 [1,4,0,8,11,6,10,0,3,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step222363 : Forces 13 101 12 [1,4,0,8,11,6,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315671⟩, True.intro⟩, step315672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315673 : Forces 13 101 13 [1,4,0,8,0,6,10,11,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step315674 : Forces 13 101 13 [1,4,12,8,0,6,10,11,3,0,7,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step385626 : Forces 13 101 14 [1,4,0,8,12,6,10,11,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385627 : Forces 13 101 14 [1,4,13,8,12,6,10,11,3,0,7,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step385628 : Forces 13 101 14 [1,4,0,8,12,6,10,11,3,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step315675 : Forces 13 101 13 [1,4,0,8,12,6,10,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step385626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315676 : Forces 13 101 13 [1,4,0,8,0,6,10,11,3,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step222364 : Forces 13 101 12 [1,4,0,8,0,6,10,11,3,0,7,2] [] Required := by
  refine splitGap ?_ step315673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315674⟩, True.intro⟩, step315675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315677 : Forces 13 101 13 [1,4,0,8,0,6,10,0,3,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step315678 : Forces 13 101 13 [1,4,12,8,0,6,10,0,3,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step315679 : Forces 13 101 13 [1,4,0,8,12,6,10,0,3,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step315680 : Forces 13 101 13 [1,4,0,8,0,6,10,12,3,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step222365 : Forces 13 101 12 [1,4,0,8,0,6,10,0,3,11,7,2] [] Required := by
  refine splitGap ?_ step315677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315678⟩, True.intro⟩, step315679⟩, True.intro⟩, True.intro⟩, step315680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144234 : Forces 13 101 11 [1,4,0,8,0,6,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222362⟩, True.intro⟩, step222363⟩, True.intro⟩, True.intro⟩, step222364⟩, True.intro⟩, step222365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222366 : Forces 13 101 12 [1,4,0,8,0,6,0,10,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step315681 : Forces 13 101 13 [1,4,11,8,0,6,0,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step315682 : Forces 13 101 13 [1,4,11,8,12,6,0,10,3,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step422950 : Forces 13 101 15 [1,4,11,8,0,6,12,10,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step422951 : Forces 13 101 15 [1,4,11,8,14,6,12,10,3,0,7,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step422952 : Forces 13 101 15 [1,4,11,8,0,6,12,10,3,14,7,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step385629 : Forces 13 101 14 [1,4,11,8,0,6,12,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step422950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315683 : Forces 13 101 13 [1,4,11,8,0,6,12,10,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step385629
  decide +kernel

theorem step315684 : Forces 13 101 13 [1,4,11,8,0,6,0,10,3,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step222367 : Forces 13 101 12 [1,4,11,8,0,6,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315682⟩, True.intro⟩, step315683⟩, True.intro⟩, True.intro⟩, step315684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315685 : Forces 13 101 13 [1,4,0,8,11,6,0,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step315686 : Forces 13 101 13 [1,4,12,8,11,6,0,10,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step315687 : Forces 13 101 13 [1,4,0,8,11,6,12,10,3,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step315688 : Forces 13 101 13 [1,4,0,8,11,6,0,10,3,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step222368 : Forces 13 101 12 [1,4,0,8,11,6,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315687⟩, True.intro⟩, True.intro⟩, step315688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315689 : Forces 13 101 13 [1,4,0,8,0,6,11,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step315690 : Forces 13 101 13 [1,4,12,8,0,6,11,10,3,0,7,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step422953 : Forces 13 101 15 [1,4,0,8,12,6,11,10,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422954 : Forces 13 101 15 [1,4,14,8,12,6,11,10,3,0,7,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step422955 : Forces 13 101 15 [1,4,0,8,12,6,11,10,3,14,7,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step385630 : Forces 13 101 14 [1,4,0,8,12,6,11,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step422953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315691 : Forces 13 101 13 [1,4,0,8,12,6,11,10,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step385630
  decide +kernel

theorem step315692 : Forces 13 101 13 [1,4,0,8,0,6,11,10,3,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step222369 : Forces 13 101 12 [1,4,0,8,0,6,11,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315690⟩, True.intro⟩, step315691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222370 : Forces 13 101 12 [1,4,0,8,0,6,0,10,3,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step144235 : Forces 13 101 11 [1,4,0,8,0,6,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step222366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222367⟩, True.intro⟩, step222368⟩, True.intro⟩, step222369⟩, True.intro⟩, True.intro⟩, step222370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222371 : Forces 13 101 12 [1,4,0,8,0,6,0,0,3,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step222372 : Forces 13 101 12 [1,4,11,8,0,6,0,0,3,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step222373 : Forces 13 101 12 [1,4,0,8,11,6,0,0,3,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step222374 : Forces 13 101 12 [1,4,0,8,0,6,11,0,3,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step222375 : Forces 13 101 12 [1,4,0,8,0,6,0,11,3,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step144236 : Forces 13 101 11 [1,4,0,8,0,6,0,0,3,10,7,2] [] Required := by
  refine splitGap ?_ step222371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222372⟩, True.intro⟩, step222373⟩, True.intro⟩, step222374⟩, step222375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83374 : Forces 13 101 10 [1,4,0,8,0,6,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144232⟩, True.intro⟩, step144233⟩, True.intro⟩, step144234⟩, step144235⟩, True.intro⟩, step144236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40015 : Forces 13 101 9 [1,4,0,8,0,6,0,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83374
  decide +kernel

theorem step144237 : Forces 13 101 11 [1,4,0,0,8,6,0,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step144238 : Forces 13 101 11 [1,4,10,0,8,6,0,0,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step222376 : Forces 13 101 12 [1,4,0,10,8,6,0,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step222377 : Forces 13 101 12 [1,4,11,10,8,6,0,0,3,0,7,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step315693 : Forces 13 101 13 [1,4,0,10,8,6,11,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315694 : Forces 13 101 13 [1,4,12,10,8,6,11,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step385631 : Forces 13 101 14 [1,4,0,10,8,6,11,12,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385632 : Forces 13 101 14 [1,4,13,10,8,6,11,12,3,0,7,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step385633 : Forces 13 101 14 [1,4,0,10,8,6,11,12,3,13,7,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step315695 : Forces 13 101 13 [1,4,0,10,8,6,11,12,3,0,7,2] [] Required := by
  refine splitGap ?_ step385631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315696 : Forces 13 101 13 [1,4,0,10,8,6,11,0,3,12,7,2] [] Required := by
  refine collision 3 6 8 12 24 ?_
  decide +kernel

theorem step222378 : Forces 13 101 12 [1,4,0,10,8,6,11,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315695⟩, True.intro⟩, step315696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222379 : Forces 13 101 12 [1,4,0,10,8,6,0,11,3,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step222380 : Forces 13 101 12 [1,4,0,10,8,6,0,0,3,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step144239 : Forces 13 101 11 [1,4,0,10,8,6,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222378⟩, step222379⟩, True.intro⟩, step222380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222381 : Forces 13 101 12 [1,4,0,0,8,6,10,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step222382 : Forces 13 101 12 [1,4,11,0,8,6,10,0,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step315697 : Forces 13 101 13 [1,4,0,11,8,6,10,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315698 : Forces 13 101 13 [1,4,12,11,8,6,10,0,3,0,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step315699 : Forces 13 101 13 [1,4,0,11,8,6,10,12,3,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step315700 : Forces 13 101 13 [1,4,0,11,8,6,10,0,3,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step222383 : Forces 13 101 12 [1,4,0,11,8,6,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315699⟩, True.intro⟩, step315700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222384 : Forces 13 101 12 [1,4,0,0,8,6,10,11,3,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step222385 : Forces 13 101 12 [1,4,0,0,8,6,10,0,3,11,7,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step144240 : Forces 13 101 11 [1,4,0,0,8,6,10,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222382⟩, step222383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222384⟩, True.intro⟩, step222385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222386 : Forces 13 101 12 [1,4,0,0,8,6,0,10,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step315701 : Forces 13 101 13 [1,4,11,0,8,6,0,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step315702 : Forces 13 101 13 [1,4,11,12,8,6,0,10,3,0,7,2] [] Required := by
  refine priced 28 [(1,p 0x64c524629054939849ca),(2,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step450141 : Forces 13 101 18 [1,4,11,0,8,6,12,10,3,0,7,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450142 : Forces 13 101 18 [1,4,11,17,8,6,12,10,3,0,7,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step450143 : Forces 13 101 18 [1,4,11,0,8,6,12,10,3,17,7,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step447886 : Forces 13 101 17 [1,4,11,0,8,6,12,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step450141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440561 : Forces 13 101 16 [1,4,11,0,8,6,12,10,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step447886
  decide +kernel

theorem step422956 : Forces 13 101 15 [1,4,11,0,8,6,12,10,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step440561
  decide +kernel

theorem step385634 : Forces 13 101 14 [1,4,11,0,8,6,12,10,3,0,7,2] [] Required := by
  refine advance 4 6 ?_ step422956
  decide +kernel

theorem step315703 : Forces 13 101 13 [1,4,11,0,8,6,12,10,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step385634
  decide +kernel

theorem step315704 : Forces 13 101 13 [1,4,11,0,8,6,0,10,3,12,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step222387 : Forces 13 101 12 [1,4,11,0,8,6,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315702⟩, True.intro⟩, True.intro⟩, step315703⟩, True.intro⟩, True.intro⟩, step315704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315705 : Forces 13 101 13 [1,4,0,11,8,6,0,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step315706 : Forces 13 101 13 [1,4,12,11,8,6,0,10,3,0,7,2] [] Required := by
  refine priced 28 [(1,p 0x64c524629054939849ca),(2,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step315707 : Forces 13 101 13 [1,4,0,11,8,6,12,10,3,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step315708 : Forces 13 101 13 [1,4,0,11,8,6,0,10,3,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step222388 : Forces 13 101 12 [1,4,0,11,8,6,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315706⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315707⟩, True.intro⟩, True.intro⟩, step315708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315709 : Forces 13 101 13 [1,4,0,0,8,6,11,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step315710 : Forces 13 101 13 [1,4,12,0,8,6,11,10,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step315711 : Forces 13 101 13 [1,4,0,12,8,6,11,10,3,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step315712 : Forces 13 101 13 [1,4,0,0,8,6,11,10,3,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step222389 : Forces 13 101 12 [1,4,0,0,8,6,11,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315710⟩, step315711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222390 : Forces 13 101 12 [1,4,0,0,8,6,0,10,3,11,7,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step144241 : Forces 13 101 11 [1,4,0,0,8,6,0,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step222386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222387⟩, step222388⟩, True.intro⟩, True.intro⟩, step222389⟩, True.intro⟩, True.intro⟩, step222390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144242 : Forces 13 101 11 [1,4,0,0,8,6,0,0,3,10,7,2] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step83375 : Forces 13 101 10 [1,4,0,0,8,6,0,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144238⟩, step144239⟩, True.intro⟩, True.intro⟩, step144240⟩, step144241⟩, True.intro⟩, step144242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40016 : Forces 13 101 9 [1,4,0,0,8,6,0,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83375
  decide +kernel

theorem step144243 : Forces 13 101 11 [1,4,0,0,0,6,8,0,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step144244 : Forces 13 101 11 [1,4,10,0,0,6,8,0,3,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step222391 : Forces 13 101 12 [1,4,0,10,0,6,8,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step315713 : Forces 13 101 13 [1,4,11,10,0,6,8,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step315714 : Forces 13 101 13 [1,4,11,10,12,6,8,0,3,0,7,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step315715 : Forces 13 101 13 [1,4,11,10,0,6,8,12,3,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step315716 : Forces 13 101 13 [1,4,11,10,0,6,8,0,3,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step222392 : Forces 13 101 12 [1,4,11,10,0,6,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315714⟩, True.intro⟩, True.intro⟩, step315715⟩, True.intro⟩, step315716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315717 : Forces 13 101 13 [1,4,0,10,11,6,8,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315718 : Forces 13 101 13 [1,4,12,10,11,6,8,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step385635 : Forces 13 101 14 [1,4,0,10,11,6,8,12,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385636 : Forces 13 101 14 [1,4,13,10,11,6,8,12,3,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step385637 : Forces 13 101 14 [1,4,0,10,11,6,8,12,3,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step315719 : Forces 13 101 13 [1,4,0,10,11,6,8,12,3,0,7,2] [] Required := by
  refine splitGap ?_ step385635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315720 : Forces 13 101 13 [1,4,0,10,11,6,8,0,3,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step222393 : Forces 13 101 12 [1,4,0,10,11,6,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315719⟩, True.intro⟩, step315720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222394 : Forces 13 101 12 [1,4,0,10,0,6,8,11,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step222395 : Forces 13 101 12 [1,4,0,10,0,6,8,0,3,11,7,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step144245 : Forces 13 101 11 [1,4,0,10,0,6,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222392⟩, True.intro⟩, step222393⟩, True.intro⟩, True.intro⟩, step222394⟩, True.intro⟩, step222395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222396 : Forces 13 101 12 [1,4,0,0,10,6,8,0,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step222397 : Forces 13 101 12 [1,4,11,0,10,6,8,0,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step315721 : Forces 13 101 13 [1,4,0,11,10,6,8,0,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315722 : Forces 13 101 13 [1,4,12,11,10,6,8,0,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step385638 : Forces 13 101 14 [1,4,0,11,10,6,8,12,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385639 : Forces 13 101 14 [1,4,13,11,10,6,8,12,3,0,7,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step385640 : Forces 13 101 14 [1,4,0,11,10,6,8,12,3,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step315723 : Forces 13 101 13 [1,4,0,11,10,6,8,12,3,0,7,2] [] Required := by
  refine splitGap ?_ step385638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315724 : Forces 13 101 13 [1,4,0,11,10,6,8,0,3,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step222398 : Forces 13 101 12 [1,4,0,11,10,6,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step315721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315723⟩, True.intro⟩, step315724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222399 : Forces 13 101 12 [1,4,0,0,10,6,8,11,3,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step222400 : Forces 13 101 12 [1,4,0,0,10,6,8,0,3,11,7,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step144246 : Forces 13 101 11 [1,4,0,0,10,6,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step222396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222397⟩, step222398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222399⟩, True.intro⟩, step222400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222401 : Forces 13 101 12 [1,4,0,0,0,6,8,10,3,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step222402 : Forces 13 101 12 [1,4,11,0,0,6,8,10,3,0,7,2] [] Required := by
  refine priced 10000 [(1111,p 0x32629229481e58841842082102),(1111,p 0x1529491a2108),(3334,p 0x162108)] ?_
  decide +kernel

theorem step315725 : Forces 13 101 13 [1,4,0,11,0,6,8,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step315726 : Forces 13 101 13 [1,4,12,11,0,6,8,10,3,0,7,2] [] Required := by
  refine collision 1 4 5 9 27 ?_
  decide +kernel

theorem step315727 : Forces 13 101 13 [1,4,0,11,12,6,8,10,3,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step315728 : Forces 13 101 13 [1,4,0,11,0,6,8,10,3,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step222403 : Forces 13 101 12 [1,4,0,11,0,6,8,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315726⟩, True.intro⟩, step315727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315729 : Forces 13 101 13 [1,4,0,0,11,6,8,10,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step315730 : Forces 13 101 13 [1,4,12,0,11,6,8,10,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step440562 : Forces 13 101 16 [1,4,0,12,11,6,8,10,3,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440563 : Forces 13 101 16 [1,4,15,12,11,6,8,10,3,0,7,2] [] Required := by
  refine collision 2 4 5 9 27 ?_
  decide +kernel

theorem step440564 : Forces 13 101 16 [1,4,0,12,11,6,8,10,3,15,7,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step422957 : Forces 13 101 15 [1,4,0,12,11,6,8,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step440562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385641 : Forces 13 101 14 [1,4,0,12,11,6,8,10,3,0,7,2] [] Required := by
  refine advance 5 7 ?_ step422957
  decide +kernel

theorem step315731 : Forces 13 101 13 [1,4,0,12,11,6,8,10,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step385641
  decide +kernel

theorem step315732 : Forces 13 101 13 [1,4,0,0,11,6,8,10,3,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step222404 : Forces 13 101 12 [1,4,0,0,11,6,8,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step315729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315730⟩, step315731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222405 : Forces 13 101 12 [1,4,0,0,0,6,8,10,3,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step144247 : Forces 13 101 11 [1,4,0,0,0,6,8,10,3,0,7,2] [] Required := by
  refine splitGap ?_ step222401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222402⟩, step222403⟩, step222404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222406 : Forces 13 101 12 [1,4,0,0,0,6,8,0,3,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step222407 : Forces 13 101 12 [1,4,11,0,0,6,8,0,3,10,7,2] [] Required := by
  refine priced 2 [(1,p 0x94206922106)] ?_
  decide +kernel

theorem step315733 : Forces 13 101 13 [1,4,0,11,0,6,8,0,3,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step315734 : Forces 13 101 13 [1,4,12,11,0,6,8,0,3,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step440565 : Forces 13 101 16 [1,4,0,11,12,6,8,0,3,10,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step440566 : Forces 13 101 16 [1,4,15,11,12,6,8,0,3,10,7,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step440567 : Forces 13 101 16 [1,4,0,11,12,6,8,15,3,10,7,2] [] Required := by
  refine collision 3 7 7 12 37 ?_
  decide +kernel

theorem step422958 : Forces 13 101 15 [1,4,0,11,12,6,8,0,3,10,7,2] [] Required := by
  refine splitGap ?_ step440565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385642 : Forces 13 101 14 [1,4,0,11,12,6,8,0,3,10,7,2] [] Required := by
  refine advance 5 7 ?_ step422958
  decide +kernel

theorem step315735 : Forces 13 101 13 [1,4,0,11,12,6,8,0,3,10,7,2] [] Required := by
  refine advance 8 10 ?_ step385642
  decide +kernel

theorem step315736 : Forces 13 101 13 [1,4,0,11,0,6,8,12,3,10,7,2] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step222408 : Forces 13 101 12 [1,4,0,11,0,6,8,0,3,10,7,2] [] Required := by
  refine splitGap ?_ step315733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315734⟩, True.intro⟩, step315735⟩, True.intro⟩, True.intro⟩, step315736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222409 : Forces 13 101 12 [1,4,0,0,11,6,8,0,3,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step222410 : Forces 13 101 12 [1,4,0,0,0,6,8,11,3,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step144248 : Forces 13 101 11 [1,4,0,0,0,6,8,0,3,10,7,2] [] Required := by
  refine splitGap ?_ step222406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222407⟩, step222408⟩, step222409⟩, True.intro⟩, True.intro⟩, step222410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83376 : Forces 13 101 10 [1,4,0,0,0,6,8,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step144243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144244⟩, step144245⟩, step144246⟩, True.intro⟩, True.intro⟩, step144247⟩, True.intro⟩, step144248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40017 : Forces 13 101 9 [1,4,0,0,0,6,8,0,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83376
  decide +kernel

end Pure13L101
