import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36767 : Forces 13 101 9 [1,4,7,0,0,3,0,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62278a41852082902),(1,p 0xcb262924d320e61e68841842082102),(1,p 0x3262944d11ce61a2908)] ?_
  decide +kernel

theorem step36768 : Forces 13 101 9 [1,4,7,8,0,3,0,0,6,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c7398314a)] ?_
  decide +kernel

theorem step36769 : Forces 13 101 9 [1,4,7,0,8,3,0,0,6,0,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step36770 : Forces 13 101 9 [1,4,7,0,0,3,8,0,6,0,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step77601 : Forces 13 101 10 [1,4,7,0,0,3,0,8,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62278a41852082902),(1,p 0x32c98a49320e61e68841842082102),(1,p 0xc98a5111ce61a2908)] ?_
  decide +kernel

theorem step77602 : Forces 13 101 10 [1,4,7,9,0,3,0,8,6,0,0,2] [] Required := by
  refine priced 10005 [(426,p 0x32c98a48c520992731118a40c51862883142),(1489,p 0x32c94a49120e61a2948),(213,p 0x325294447398314a),(106,p 0x62d6)] ?_
  decide +kernel

theorem step77603 : Forces 13 101 10 [1,4,7,0,9,3,0,8,6,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step77604 : Forces 13 101 10 [1,4,7,0,0,3,9,8,6,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step77605 : Forces 13 101 10 [1,4,7,0,0,3,0,8,6,9,0,2] [] Required := by
  refine priced 10001 [(500,p 0x3262d4316918b41528e62268c41862083102),(667,p 0x19316a16b49120e61a48841842082102),(1000,p 0x18b58f1ce61a2108),(333,p 0x62d61ce71a2108)] ?_
  decide +kernel

theorem step77606 : Forces 13 101 10 [1,4,7,0,0,3,0,8,6,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step36771 : Forces 13 101 9 [1,4,7,0,0,3,0,8,6,0,0,2] [] Required := by
  refine splitGap ?_ step77601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77602⟩, step77603⟩, True.intro⟩, step77604⟩, True.intro⟩, True.intro⟩, step77605⟩, step77606⟩, True.intro⟩
  decide +kernel

theorem step77607 : Forces 13 101 10 [1,4,7,0,0,3,0,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62278a41852082902),(1,p 0x64c5a862d24d320e61e68841842082102),(1,p 0x3262d44d11ce61a2908)] ?_
  decide +kernel

theorem step77608 : Forces 13 101 10 [1,4,7,9,0,3,0,0,6,8,0,2] [] Required := by
  refine priced 9998 [(333,p 0x3262d4316932a9473111ca40c51862883142),(111,p 0xc98b50c5a4aaa51cc3c62902946),(1667,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step77609 : Forces 13 101 10 [1,4,7,0,9,3,0,0,6,8,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step77610 : Forces 13 101 10 [1,4,7,0,0,3,9,0,6,8,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step77611 : Forces 13 101 10 [1,4,7,0,0,3,0,9,6,8,0,2] [] Required := by
  refine priced 10001 [(500,p 0x3262d4316918b41528e62268c41862083102),(667,p 0x19316a16b49120e61a48841842082102),(1000,p 0x18b58f1ce61a2108),(333,p 0x62d61ce71a2108)] ?_
  decide +kernel

theorem step77612 : Forces 13 101 10 [1,4,7,0,0,3,0,0,6,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step36772 : Forces 13 101 9 [1,4,7,0,0,3,0,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step77607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77608⟩, step77609⟩, True.intro⟩, step77610⟩, step77611⟩, True.intro⟩, True.intro⟩, step77612⟩, True.intro⟩
  decide +kernel

theorem step77613 : Forces 13 101 10 [1,4,7,0,0,3,0,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step77614 : Forces 13 101 10 [1,4,7,9,0,3,0,0,6,0,8,2] [] Required := by
  refine priced 11 [(1,p 0x1931492a992730f18a40c51852882942),(1,p 0xc94a4933c7398314a),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step77615 : Forces 13 101 10 [1,4,7,0,9,3,0,0,6,0,8,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step77616 : Forces 13 101 10 [1,4,7,0,0,3,9,0,6,0,8,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step379824 : Forces 13 101 14 [1,4,7,0,0,3,0,9,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step419823 : Forces 13 101 15 [1,4,7,13,0,3,0,9,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step419824 : Forces 13 101 15 [1,4,7,13,14,3,0,9,6,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step419825 : Forces 13 101 15 [1,4,7,13,0,3,14,9,6,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa528294a)] ?_
  decide +kernel

theorem step419826 : Forces 13 101 15 [1,4,7,13,0,3,0,9,6,14,8,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step379825 : Forces 13 101 14 [1,4,7,13,0,3,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step419823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419824⟩, True.intro⟩, step419825⟩, True.intro⟩, True.intro⟩, step419826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379826 : Forces 13 101 14 [1,4,7,0,13,3,0,9,6,0,8,2] [] Required := by
  refine priced 2 [(1,p 0x52943c73982108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step379827 : Forces 13 101 14 [1,4,7,0,0,3,13,9,6,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x32629229481e68841842082102),(2,p 0x294a1a2108)] ?_
  decide +kernel

theorem step419827 : Forces 13 101 15 [1,4,7,0,0,3,0,9,6,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x1324e62278a41852082902),(1,p 0x1320e61e68841842082102),(1,p 0x111ce61a2908)] ?_
  decide +kernel

theorem step419828 : Forces 13 101 15 [1,4,7,14,0,3,0,9,6,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step419829 : Forces 13 101 15 [1,4,7,0,14,3,0,9,6,13,8,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step419830 : Forces 13 101 15 [1,4,7,0,0,3,14,9,6,13,8,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step379828 : Forces 13 101 14 [1,4,7,0,0,3,0,9,6,13,8,2] [] Required := by
  refine splitGap ?_ step419827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419828⟩, step419829⟩, True.intro⟩, step419830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307364 : Forces 13 101 13 [1,4,7,0,0,3,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step379824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379825⟩, step379826⟩, True.intro⟩, step379827⟩, True.intro⟩, True.intro⟩, step379828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214750 : Forces 13 101 12 [1,4,7,0,0,3,0,9,6,0,8,2] [] Required := by
  refine advance 0 3 ?_ step307364
  decide +kernel

theorem step137883 : Forces 13 101 11 [1,4,7,0,0,3,0,9,6,0,8,2] [] Required := by
  refine advance 1 3 ?_ step214750
  decide +kernel

theorem step77617 : Forces 13 101 10 [1,4,7,0,0,3,0,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137883
  decide +kernel

theorem step77618 : Forces 13 101 10 [1,4,7,0,0,3,0,0,6,9,8,2] [] Required := by
  refine priced 2 [(1,p 0x133c73986922106)] ?_
  decide +kernel

theorem step36773 : Forces 13 101 9 [1,4,7,0,0,3,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step77613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77614⟩, step77615⟩, True.intro⟩, step77616⟩, step77617⟩, True.intro⟩, step77618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16453 : Forces 13 101 8 [1,4,7,0,0,3,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step36767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36768⟩, step36769⟩, True.intro⟩, step36770⟩, step36771⟩, True.intro⟩, step36772⟩, step36773⟩, True.intro⟩
  decide +kernel

theorem step36774 : Forces 13 101 9 [1,4,0,7,0,3,0,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step36775 : Forces 13 101 9 [1,4,8,7,0,3,0,0,6,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c7398314a)] ?_
  decide +kernel

theorem step36776 : Forces 13 101 9 [1,4,0,7,8,3,0,0,6,0,0,2] [] Required := by
  refine priced 9999 [(417,p 0x659314932a94730939441c834618830c2),(416,p 0x659314932992730839439c834618830c2),(834,p 0x64a52839ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step36777 : Forces 13 101 9 [1,4,0,7,0,3,8,0,6,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step77619 : Forces 13 101 10 [1,4,0,7,0,3,0,8,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77620 : Forces 13 101 10 [1,4,9,7,0,3,0,8,6,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step77621 : Forces 13 101 10 [1,4,0,7,9,3,0,8,6,0,0,2] [] Required := by
  refine priced 9997 [(500,p 0x32c98a48c520a94730939449c834618830c2),(333,p 0x32c98a48c520992730839439c834618830c2),(1500,p 0x325294)] ?_
  decide +kernel

theorem step77622 : Forces 13 101 10 [1,4,0,7,0,3,9,8,6,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0xcb26292294822394824418820c2),(834,p 0x6592d491e314824418820c2),(833,p 0x5ad6)] ?_
  decide +kernel

theorem step77623 : Forces 13 101 10 [1,4,0,7,0,3,0,8,6,9,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d4316918b41528e622394834618830c2),(555,p 0x3262d4316918b41324e61e314824418820c2)] ?_
  decide +kernel

theorem step137884 : Forces 13 101 11 [1,4,0,7,0,3,0,8,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137885 : Forces 13 101 11 [1,4,10,7,0,3,0,8,6,0,9,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step137886 : Forces 13 101 11 [1,4,0,7,10,3,0,8,6,0,9,2] [] Required := by
  refine priced 9997 [(500,p 0xc98a48c520a94730939449c834618830c2),(333,p 0xc98a48c520992730839439c834618830c2),(1500,p 0x5294)] ?_
  decide +kernel

theorem step137887 : Forces 13 101 11 [1,4,0,7,0,3,10,8,6,0,9,2] [] Required := by
  refine priced 9997 [(333,p 0xc98a48c5205a8e294626414834618830c2),(667,p 0x32629229481e314824418820c2),(333,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step137888 : Forces 13 101 11 [1,4,0,7,0,3,0,8,6,10,9,2] [] Required := by
  refine priced 10003 [(1429,p 0x1324e61e31482c418820c2),(1428,p 0x294a)] ?_
  decide +kernel

theorem step77624 : Forces 13 101 10 [1,4,0,7,0,3,0,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step137884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137885⟩, True.intro⟩, step137886⟩, True.intro⟩, step137887⟩, True.intro⟩, True.intro⟩, step137888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36778 : Forces 13 101 9 [1,4,0,7,0,3,0,8,6,0,0,2] [] Required := by
  refine splitGap ?_ step77619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77620⟩, True.intro⟩, step77621⟩, True.intro⟩, step77622⟩, True.intro⟩, True.intro⟩, step77623⟩, step77624⟩, True.intro⟩
  decide +kernel

theorem step77625 : Forces 13 101 10 [1,4,0,7,0,3,0,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step77626 : Forces 13 101 10 [1,4,9,7,0,3,0,0,6,8,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step137889 : Forces 13 101 11 [1,4,0,7,9,3,0,0,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step137890 : Forces 13 101 11 [1,4,10,7,9,3,0,0,6,8,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step137891 : Forces 13 101 11 [1,4,0,7,9,3,10,0,6,8,0,2] [] Required := by
  refine priced 10000 [(526,p 0x19316a18b499290714830941442083c618830c2),(527,p 0x64c5a862d24c941c420c24418820c2),(1315,p 0x62d6)] ?_
  decide +kernel

theorem step137892 : Forces 13 101 11 [1,4,0,7,9,3,0,10,6,8,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step137893 : Forces 13 101 11 [1,4,0,7,9,3,0,0,6,8,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step77627 : Forces 13 101 10 [1,4,0,7,9,3,0,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step137889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137891⟩, step137892⟩, True.intro⟩, True.intro⟩, step137893⟩, True.intro⟩
  decide +kernel

theorem step77628 : Forces 13 101 10 [1,4,0,7,0,3,9,0,6,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step77629 : Forces 13 101 10 [1,4,0,7,0,3,0,9,6,8,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d4316918b41528e622394834618830c2),(555,p 0x3262d4316918b41324e61e314824418820c2)] ?_
  decide +kernel

theorem step137894 : Forces 13 101 11 [1,4,0,7,0,3,0,0,6,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step137895 : Forces 13 101 11 [1,4,10,7,0,3,0,0,6,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step137896 : Forces 13 101 11 [1,4,0,7,10,3,0,0,6,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step137897 : Forces 13 101 11 [1,4,0,7,0,3,10,0,6,8,9,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x2a420e21061e394824418820c2)] ?_
  decide +kernel

theorem step137898 : Forces 13 101 11 [1,4,0,7,0,3,0,10,6,8,9,2] [] Required := by
  refine priced 10003 [(1429,p 0x1324e61e31482c418820c2),(1428,p 0x294a)] ?_
  decide +kernel

theorem step77630 : Forces 13 101 10 [1,4,0,7,0,3,0,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step137894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137895⟩, True.intro⟩, step137896⟩, True.intro⟩, step137897⟩, step137898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36779 : Forces 13 101 9 [1,4,0,7,0,3,0,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step77625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77626⟩, True.intro⟩, step77627⟩, True.intro⟩, step77628⟩, step77629⟩, True.intro⟩, True.intro⟩, step77630⟩, True.intro⟩
  decide +kernel

theorem step77631 : Forces 13 101 10 [1,4,0,7,0,3,0,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214751 : Forces 13 101 12 [1,4,9,7,0,3,0,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step214752 : Forces 13 101 12 [1,4,9,7,11,3,0,0,6,0,8,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step214753 : Forces 13 101 12 [1,4,9,7,0,3,11,0,6,0,8,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step307365 : Forces 13 101 13 [1,4,9,7,0,3,0,11,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step307366 : Forces 13 101 13 [1,4,9,7,12,3,0,11,6,0,8,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step307367 : Forces 13 101 13 [1,4,9,7,0,3,12,11,6,0,8,2] [] Required := by
  refine priced 4 [(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step307368 : Forces 13 101 13 [1,4,9,7,0,3,0,11,6,12,8,2] [] Required := by
  refine collision 1 4 9 11 20 ?_
  decide +kernel

theorem step214754 : Forces 13 101 12 [1,4,9,7,0,3,0,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step307365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307366⟩, True.intro⟩, step307367⟩, True.intro⟩, True.intro⟩, step307368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214755 : Forces 13 101 12 [1,4,9,7,0,3,0,0,6,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step137899 : Forces 13 101 11 [1,4,9,7,0,3,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step214751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214752⟩, True.intro⟩, step214753⟩, step214754⟩, True.intro⟩, step214755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77632 : Forces 13 101 10 [1,4,9,7,0,3,0,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137899
  decide +kernel

theorem step214756 : Forces 13 101 12 [1,4,0,7,9,3,0,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step214757 : Forces 13 101 12 [1,4,11,7,9,3,0,0,6,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step379829 : Forces 13 101 14 [1,4,0,7,9,3,11,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step379830 : Forces 13 101 14 [1,4,13,7,9,3,11,0,6,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step379831 : Forces 13 101 14 [1,4,0,7,9,3,11,13,6,0,8,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step379832 : Forces 13 101 14 [1,4,0,7,9,3,11,0,6,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step307369 : Forces 13 101 13 [1,4,0,7,9,3,11,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step379829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379831⟩, True.intro⟩, step379832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214758 : Forces 13 101 12 [1,4,0,7,9,3,11,0,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step307369
  decide +kernel

theorem step214759 : Forces 13 101 12 [1,4,0,7,9,3,0,11,6,0,8,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step214760 : Forces 13 101 12 [1,4,0,7,9,3,0,0,6,11,8,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step137900 : Forces 13 101 11 [1,4,0,7,9,3,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step214756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214758⟩, step214759⟩, True.intro⟩, step214760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77633 : Forces 13 101 10 [1,4,0,7,9,3,0,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137900
  decide +kernel

theorem step214761 : Forces 13 101 12 [1,4,0,7,0,3,9,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step379833 : Forces 13 101 14 [1,4,11,7,0,3,9,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step379834 : Forces 13 101 14 [1,4,11,7,13,3,9,0,6,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step379835 : Forces 13 101 14 [1,4,11,7,0,3,9,13,6,0,8,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step379836 : Forces 13 101 14 [1,4,11,7,0,3,9,0,6,13,8,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step307370 : Forces 13 101 13 [1,4,11,7,0,3,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step379833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379834⟩, True.intro⟩, True.intro⟩, step379835⟩, True.intro⟩, step379836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214762 : Forces 13 101 12 [1,4,11,7,0,3,9,0,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step307370
  decide +kernel

theorem step379837 : Forces 13 101 14 [1,4,0,7,11,3,9,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step379838 : Forces 13 101 14 [1,4,13,7,11,3,9,0,6,0,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step379839 : Forces 13 101 14 [1,4,0,7,11,3,9,13,6,0,8,2] [] Required := by
  refine priced 10005 [(667,p 0x326292314818a38a518528a3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step379840 : Forces 13 101 14 [1,4,0,7,11,3,9,0,6,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step307371 : Forces 13 101 13 [1,4,0,7,11,3,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step379837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379839⟩, True.intro⟩, step379840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214763 : Forces 13 101 12 [1,4,0,7,11,3,9,0,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step307371
  decide +kernel

theorem step379841 : Forces 13 101 14 [1,4,0,7,0,3,9,11,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step379842 : Forces 13 101 14 [1,4,13,7,0,3,9,11,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step379843 : Forces 13 101 14 [1,4,0,7,13,3,9,11,6,0,8,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step379844 : Forces 13 101 14 [1,4,0,7,0,3,9,11,6,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step307372 : Forces 13 101 13 [1,4,0,7,0,3,9,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step379841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379842⟩, True.intro⟩, step379843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214764 : Forces 13 101 12 [1,4,0,7,0,3,9,11,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step307372
  decide +kernel

theorem step379845 : Forces 13 101 14 [1,4,0,7,0,3,9,0,6,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step379846 : Forces 13 101 14 [1,4,13,7,0,3,9,0,6,11,8,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step379847 : Forces 13 101 14 [1,4,0,7,13,3,9,0,6,11,8,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step379848 : Forces 13 101 14 [1,4,0,7,0,3,9,13,6,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step307373 : Forces 13 101 13 [1,4,0,7,0,3,9,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step379845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379846⟩, True.intro⟩, step379847⟩, True.intro⟩, True.intro⟩, step379848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214765 : Forces 13 101 12 [1,4,0,7,0,3,9,0,6,11,8,2] [] Required := by
  refine advance 5 7 ?_ step307373
  decide +kernel

theorem step137901 : Forces 13 101 11 [1,4,0,7,0,3,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step214761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214762⟩, True.intro⟩, step214763⟩, True.intro⟩, True.intro⟩, step214764⟩, True.intro⟩, step214765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77634 : Forces 13 101 10 [1,4,0,7,0,3,9,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137901
  decide +kernel

theorem step214766 : Forces 13 101 12 [1,4,0,7,0,3,0,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214767 : Forces 13 101 12 [1,4,11,7,0,3,0,9,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step307374 : Forces 13 101 13 [1,4,0,7,11,3,0,9,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step307375 : Forces 13 101 13 [1,4,12,7,11,3,0,9,6,0,8,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step307376 : Forces 13 101 13 [1,4,0,7,11,3,12,9,6,0,8,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step307377 : Forces 13 101 13 [1,4,0,7,11,3,0,9,6,12,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step214768 : Forces 13 101 12 [1,4,0,7,11,3,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step307374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307376⟩, True.intro⟩, True.intro⟩, step307377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307378 : Forces 13 101 13 [1,4,0,7,0,3,11,9,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step307379 : Forces 13 101 13 [1,4,12,7,0,3,11,9,6,0,8,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step307380 : Forces 13 101 13 [1,4,0,7,12,3,11,9,6,0,8,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step307381 : Forces 13 101 13 [1,4,0,7,0,3,11,9,6,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step214769 : Forces 13 101 12 [1,4,0,7,0,3,11,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step307378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307379⟩, True.intro⟩, step307380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307382 : Forces 13 101 13 [1,4,0,7,0,3,0,9,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step307383 : Forces 13 101 13 [1,4,12,7,0,3,0,9,6,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step307384 : Forces 13 101 13 [1,4,0,7,12,3,0,9,6,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step307385 : Forces 13 101 13 [1,4,0,7,0,3,12,9,6,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step214770 : Forces 13 101 12 [1,4,0,7,0,3,0,9,6,11,8,2] [] Required := by
  refine splitGap ?_ step307382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307383⟩, True.intro⟩, step307384⟩, True.intro⟩, step307385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137902 : Forces 13 101 11 [1,4,0,7,0,3,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step214766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214767⟩, True.intro⟩, step214768⟩, True.intro⟩, step214769⟩, True.intro⟩, True.intro⟩, step214770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77635 : Forces 13 101 10 [1,4,0,7,0,3,0,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137902
  decide +kernel

theorem step214771 : Forces 13 101 12 [1,4,0,7,0,3,0,0,6,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step214772 : Forces 13 101 12 [1,4,11,7,0,3,0,0,6,9,8,2] [] Required := by
  refine collision 0 4 8 11 23 ?_
  decide +kernel

theorem step307386 : Forces 13 101 13 [1,4,0,7,11,3,0,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step307387 : Forces 13 101 13 [1,4,12,7,11,3,0,0,6,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step307388 : Forces 13 101 13 [1,4,0,7,11,3,12,0,6,9,8,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step307389 : Forces 13 101 13 [1,4,0,7,11,3,0,12,6,9,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step214773 : Forces 13 101 12 [1,4,0,7,11,3,0,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step307386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307388⟩, step307389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307390 : Forces 13 101 13 [1,4,0,7,0,3,11,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step307391 : Forces 13 101 13 [1,4,12,7,0,3,11,0,6,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step307392 : Forces 13 101 13 [1,4,0,7,12,3,11,0,6,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step307393 : Forces 13 101 13 [1,4,0,7,0,3,11,12,6,9,8,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step214774 : Forces 13 101 12 [1,4,0,7,0,3,11,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step307390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307391⟩, True.intro⟩, step307392⟩, True.intro⟩, True.intro⟩, step307393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214775 : Forces 13 101 12 [1,4,0,7,0,3,0,11,6,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step137903 : Forces 13 101 11 [1,4,0,7,0,3,0,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step214771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214772⟩, True.intro⟩, step214773⟩, True.intro⟩, step214774⟩, step214775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77636 : Forces 13 101 10 [1,4,0,7,0,3,0,0,6,9,8,2] [] Required := by
  refine advance 10 12 ?_ step137903
  decide +kernel

theorem step36780 : Forces 13 101 9 [1,4,0,7,0,3,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step77631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77632⟩, True.intro⟩, step77633⟩, True.intro⟩, step77634⟩, step77635⟩, True.intro⟩, step77636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16454 : Forces 13 101 8 [1,4,0,7,0,3,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step36774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36775⟩, True.intro⟩, step36776⟩, True.intro⟩, step36777⟩, step36778⟩, True.intro⟩, step36779⟩, step36780⟩, True.intro⟩
  decide +kernel

theorem step36781 : Forces 13 101 9 [1,4,0,0,7,3,0,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step36782 : Forces 13 101 9 [1,4,8,0,7,3,0,0,6,0,0,2] [] Required := by
  refine priced 10001 [(661,p 0x659314932a92730939478c41862083102),(86,p 0x65931492a990730739478c41862083102),(29,p 0x65931492a88e730739468c41852082902),(575,p 0x65529492239ce),(862,p 0x19294a2239ce),(574,p 0x64a52839ce)] ?_
  decide +kernel

theorem step36783 : Forces 13 101 9 [1,4,0,8,7,3,0,0,6,0,0,2] [] Required := by
  refine priced 9999 [(417,p 0x659314932a94730939441c834618830c2),(416,p 0x659314932992730839439c834618830c2),(834,p 0x64a52839ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step77637 : Forces 13 101 10 [1,4,0,0,7,3,8,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step77638 : Forces 13 101 10 [1,4,9,0,7,3,8,0,6,0,0,2] [] Required := by
  refine priced 10003 [(370,p 0x32c98a499290714830941478e41862083102),(371,p 0x32c98a497290712830941478c41862083102),(1111,p 0x64a5284210)] ?_
  decide +kernel

theorem step77639 : Forces 13 101 10 [1,4,0,9,7,3,8,0,6,0,0,2] [] Required := by
  refine priced 9999 [(226,p 0x32c98a499310718830c4144a083c718838c2),(317,p 0x32c98a499290714830a41442083c718838c2),(271,p 0x1964a52442101c318818c2),(1041,p 0x64a52818c6)] ?_
  decide +kernel

theorem step77640 : Forces 13 101 10 [1,4,0,0,7,3,8,9,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step77641 : Forces 13 101 10 [1,4,0,0,7,3,8,0,6,9,0,2] [] Required := by
  refine priced 9999 [(308,p 0x3262d4316932620e2d061482913c718838c2),(307,p 0x3262d4316932520e290612828f3c618830c2),(462,p 0x192d6a1084091c318818c2),(2769,p 0x5ad6)] ?_
  decide +kernel

theorem step77642 : Forces 13 101 10 [1,4,0,0,7,3,8,0,6,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step36784 : Forces 13 101 9 [1,4,0,0,7,3,8,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step77637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77638⟩, step77639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77640⟩, True.intro⟩, step77641⟩, step77642⟩, True.intro⟩
  decide +kernel

theorem step77643 : Forces 13 101 10 [1,4,0,0,7,3,0,8,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step77644 : Forces 13 101 10 [1,4,9,0,7,3,0,8,6,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step77645 : Forces 13 101 10 [1,4,0,9,7,3,0,8,6,0,0,2] [] Required := by
  refine priced 9997 [(500,p 0x32c98a48c520a94730939449c834618830c2),(333,p 0x32c98a48c520992730839439c834618830c2),(1500,p 0x325294)] ?_
  decide +kernel

theorem step77646 : Forces 13 101 10 [1,4,0,0,7,3,9,8,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step77647 : Forces 13 101 10 [1,4,0,0,7,3,0,8,6,9,0,2] [] Required := by
  refine priced 10003 [(741,p 0x3262d4316918b41528e612728f34618830c2),(370,p 0x64c5a888e73091c318818c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step307394 : Forces 13 101 13 [1,4,0,0,7,3,0,8,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step379849 : Forces 13 101 14 [1,4,12,0,7,3,0,8,6,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379850 : Forces 13 101 14 [1,4,12,13,7,3,0,8,6,0,9,2] [] Required := by
  refine priced 97 [(1,p 0x32629231482649cc20e510720738c39c4),(8,p 0xc98a48c520992730839439c8),(1,p 0x64c524990730839439c8),(1,p 0x32629244839839ca)] ?_
  decide +kernel

theorem step379851 : Forces 13 101 14 [1,4,12,0,7,3,13,8,6,0,9,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step439187 : Forces 13 101 16 [1,4,12,0,7,3,0,8,6,13,9,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step439188 : Forces 13 101 16 [1,4,12,15,7,3,0,8,6,13,9,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step450997 : Forces 13 101 21 [1,4,12,0,7,3,15,8,6,13,9,2] [20] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450998 : Forces 13 101 21 [1,4,12,20,7,3,15,8,6,13,9,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step450943 : Forces 13 101 20 [1,4,12,0,7,3,15,8,6,13,9,2] [] Required := by
  refine splitGap ?_ step450997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450696 : Forces 13 101 19 [1,4,12,0,7,3,15,8,6,13,9,2] [] Required := by
  refine advance 8 10 ?_ step450943
  decide +kernel

theorem step449976 : Forces 13 101 18 [1,4,12,0,7,3,15,8,6,13,9,2] [] Required := by
  refine advance 5 7 ?_ step450696
  decide +kernel

theorem step447052 : Forces 13 101 17 [1,4,12,0,7,3,15,8,6,13,9,2] [] Required := by
  refine advance 0 3 ?_ step449976
  decide +kernel

theorem step439189 : Forces 13 101 16 [1,4,12,0,7,3,15,8,6,13,9,2] [] Required := by
  refine advance 1 3 ?_ step447052
  decide +kernel

theorem step419831 : Forces 13 101 15 [1,4,12,0,7,3,0,8,6,13,9,2] [] Required := by
  refine splitGap ?_ step439187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439188⟩, True.intro⟩, True.intro⟩, step439189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379852 : Forces 13 101 14 [1,4,12,0,7,3,0,8,6,13,9,2] [] Required := by
  refine advance 7 9 ?_ step419831
  decide +kernel

theorem step307395 : Forces 13 101 13 [1,4,12,0,7,3,0,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step379849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379850⟩, True.intro⟩, True.intro⟩, step379851⟩, True.intro⟩, True.intro⟩, step379852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307396 : Forces 13 101 13 [1,4,0,12,7,3,0,8,6,0,9,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step307397 : Forces 13 101 13 [1,4,0,0,7,3,12,8,6,0,9,2] [] Required := by
  refine priced 9999 [(678,p 0x64c5246290294714a31134618830c2),(169,p 0x19314914a40d1c318818c2),(1356,p 0xa52818c6)] ?_
  decide +kernel

theorem step379853 : Forces 13 101 14 [1,4,0,0,7,3,0,8,6,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step379854 : Forces 13 101 14 [1,4,13,0,7,3,0,8,6,12,9,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step379855 : Forces 13 101 14 [1,4,0,13,7,3,0,8,6,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step379856 : Forces 13 101 14 [1,4,0,0,7,3,13,8,6,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step307398 : Forces 13 101 13 [1,4,0,0,7,3,0,8,6,12,9,2] [] Required := by
  refine splitGap ?_ step379853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379854⟩, step379855⟩, True.intro⟩, True.intro⟩, step379856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214776 : Forces 13 101 12 [1,4,0,0,7,3,0,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step307394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307395⟩, step307396⟩, True.intro⟩, True.intro⟩, step307397⟩, True.intro⟩, True.intro⟩, step307398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137904 : Forces 13 101 11 [1,4,0,0,7,3,0,8,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step214776
  decide +kernel

theorem step77648 : Forces 13 101 10 [1,4,0,0,7,3,0,8,6,0,9,2] [] Required := by
  refine advance 4 6 ?_ step137904
  decide +kernel

theorem step36785 : Forces 13 101 9 [1,4,0,0,7,3,0,8,6,0,0,2] [] Required := by
  refine splitGap ?_ step77643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77644⟩, step77645⟩, True.intro⟩, True.intro⟩, step77646⟩, True.intro⟩, True.intro⟩, step77647⟩, step77648⟩, True.intro⟩
  decide +kernel

theorem step77649 : Forces 13 101 10 [1,4,0,0,7,3,0,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step77650 : Forces 13 101 10 [1,4,9,0,7,3,0,0,6,8,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step77651 : Forces 13 101 10 [1,4,0,9,7,3,0,0,6,8,0,2] [] Required := by
  refine priced 9999 [(417,p 0x3262d4316932a94730939441c834618830c2),(416,p 0x3262d4316932992730839439c834618830c2),(834,p 0xb5ac39ce),(2500,p 0x5ad6)] ?_
  decide +kernel

theorem step214777 : Forces 13 101 12 [1,4,0,0,7,3,9,0,6,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step214778 : Forces 13 101 12 [1,4,11,0,7,3,9,0,6,8,0,2] [] Required := by
  refine priced 10006 [(385,p 0x19316a18b499290714830a41488e41872083902),(3461,p 0x18b5884202108)] ?_
  decide +kernel

theorem step214779 : Forces 13 101 12 [1,4,0,11,7,3,9,0,6,8,0,2] [] Required := by
  refine priced 50 [(2,p 0x19316a18b499290714830a41442083c618830c2),(4,p 0x64c5a862d24c941c420c24418820c2),(5,p 0x62d6)] ?_
  decide +kernel

theorem step214780 : Forces 13 101 12 [1,4,0,0,7,3,9,11,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step214781 : Forces 13 101 12 [1,4,0,0,7,3,9,0,6,8,11,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step137905 : Forces 13 101 11 [1,4,0,0,7,3,9,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step214777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214778⟩, step214779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214780⟩, True.intro⟩, True.intro⟩, step214781⟩, True.intro⟩
  decide +kernel

theorem step77652 : Forces 13 101 10 [1,4,0,0,7,3,9,0,6,8,0,2] [] Required := by
  refine advance 4 6 ?_ step137905
  decide +kernel

theorem step77653 : Forces 13 101 10 [1,4,0,0,7,3,0,9,6,8,0,2] [] Required := by
  refine priced 10003 [(741,p 0x3262d4316918b41528e612728f34618830c2),(370,p 0x64c5a888e73091c318818c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step77654 : Forces 13 101 10 [1,4,0,0,7,3,0,0,6,8,9,2] [] Required := by
  refine priced 10000 [(3333,p 0x4cf1ce60e728d1c318818c2),(3334,p 0x4210)] ?_
  decide +kernel

theorem step36786 : Forces 13 101 9 [1,4,0,0,7,3,0,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step77649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77650⟩, step77651⟩, True.intro⟩, True.intro⟩, step77652⟩, step77653⟩, True.intro⟩, True.intro⟩, step77654⟩, True.intro⟩
  decide +kernel

theorem step36787 : Forces 13 101 9 [1,4,0,0,7,3,0,0,6,0,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step16455 : Forces 13 101 8 [1,4,0,0,7,3,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step36781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36782⟩, step36783⟩, True.intro⟩, True.intro⟩, step36784⟩, step36785⟩, True.intro⟩, step36786⟩, step36787⟩, True.intro⟩
  decide +kernel

end Pure13L101
