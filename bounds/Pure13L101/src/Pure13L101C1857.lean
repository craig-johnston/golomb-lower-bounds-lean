import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1020 : Forces 13 101 5 [0,1,0,0,0,2,0,0,0,0,0,3] [4] Required := by
  refine priced 18 [(1,p 0x6596594c939889e58a310b),(1,p 0x6596534c839879a4883109),(1,p 0x6594d34473986963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step9056 : Forces 13 101 7 [4,1,0,0,0,2,0,0,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f2c518828c2),(1,p 0x32cb29a641cc3cd24418820c2),(1,p 0x32ca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step9057 : Forces 13 101 7 [4,1,6,0,0,2,0,0,0,0,0,3] [] Required := by
  refine priced 10004 [(64,p 0x1965965728e62678c41862083102),(65,p 0x1965965524e62268c41862083102),(43,p 0x196595d324e62268c41862083102),(558,p 0x1965955324e61e68a41852082102),(236,p 0x196574d120e61e58841842082102),(558,p 0x196554d120e61a48841842082102),(922,p 0x1955344739c314a)] ?_
  decide +kernel

theorem step9058 : Forces 13 101 7 [4,1,0,6,0,2,0,0,0,0,0,3] [] Required := by
  refine priced 10003 [(417,p 0x1965965728e622414834618830c2),(32,p 0x1965965524e622414834618830c2),(64,p 0x1965955320e61e394824418820c2),(128,p 0x1965955320e61e314824418820c2),(321,p 0x196594d320e61e314824418820c2),(64,p 0x196574d120e61e314824418820c2),(128,p 0x196574d120e61a314824418820c2),(64,p 0x196554d120e61a314824418820c2),(192,p 0x2e5294)] ?_
  decide +kernel

theorem step9059 : Forces 13 101 7 [4,1,0,0,6,2,0,0,0,0,0,3] [] Required := by
  refine priced 10000 [(494,p 0x1965965528e612728f34618830c2),(62,p 0x1965965324e610728f34618830c2),(61,p 0x196595d324e610728f34618830c2),(62,p 0x196595d324e610728d34618830c2),(617,p 0x196554d11ce60e728b1c318818c2),(556,p 0x2e5294)] ?_
  decide +kernel

theorem step9060 : Forces 13 101 7 [4,1,0,0,0,2,6,0,0,0,0,3] [] Required := by
  refine priced 10003 [(139,p 0x1965964c41c5a0c4d13c718838c2),(139,p 0x1965954941c4a0c44f24418820c2),(555,p 0x196594c941c420c3cd24418820c2),(417,p 0x196574c941c420c3cd24418820c2),(417,p 0x196554c841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step20096 : Forces 13 101 8 [4,1,0,0,0,2,0,6,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20097 : Forces 13 101 8 [4,1,7,0,0,2,0,6,0,0,0,3] [] Required := by
  refine priced 9999 [(588,p 0xcb2c98941524e62268c41862083102),(588,p 0xcb2a92941120e61a48841842082102),(589,p 0xcae99294111ce61a2108),(588,p 0x32a92948739c294a)] ?_
  decide +kernel

theorem step20098 : Forces 13 101 8 [4,1,0,7,0,2,0,6,0,0,0,3] [] Required := by
  refine priced 10004 [(556,p 0xcb2c98941728e622414834618830c2),(555,p 0xcb2b94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step20099 : Forces 13 101 8 [4,1,0,0,7,2,0,6,0,0,0,3] [] Required := by
  refine priced 10003 [(333,p 0xcb2c98941528e612729134618830c2),(334,p 0xcb2c98941528e612728d34618830c2),(666,p 0x6594c94a088e730b1c318818c2),(667,p 0x2e5294)] ?_
  decide +kernel

theorem step20100 : Forces 13 101 8 [4,1,0,0,0,2,7,6,0,0,0,3] [] Required := by
  refine priced 9999 [(123,p 0xcb2c98940b49c524c4d134618830c2),(741,p 0xcb2b94940949c4a4c44d24418820c2),(371,p 0x65954a4a04a4e3cd24418820c2),(617,p 0x32ca64a5034b1c318818c2),(370,p 0x5ca5282108)] ?_
  decide +kernel

theorem step20101 : Forces 13 101 8 [4,1,0,0,0,2,0,6,7,0,0,3] [] Required := by
  refine priced 10001 [(417,p 0xcb2629231482e51cc4cf34618830c2),(166,p 0xcb2629231482a49cc44d34618830c2),(334,p 0xcb262922d482649cc3cd24418820c2),(83,p 0xcb25a9229482649cc3cb24418820c2),(167,p 0x64a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step20102 : Forces 13 101 8 [4,1,0,0,0,2,0,6,0,7,0,3] [] Required := by
  refine priced 10003 [(214,p 0xc98b51931282e51cc4d134618830c2),(256,p 0xc98b51931282a51cc44f34618830c2),(43,p 0xc98b5192d282641cc3cd24418820c2),(513,p 0xc98b51729282241cc3cd24418820c2),(342,p 0xc98b51525282241cc3491c318818c2)] ?_
  decide +kernel

theorem step45655 : Forces 13 101 9 [4,1,0,0,0,2,0,6,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45656 : Forces 13 101 9 [4,1,8,0,0,2,0,6,0,0,7,3] [] Required := by
  refine priced 10001 [(370,p 0x32c98941324e62278c41862083102),(124,p 0x32c98941324e62268c41862082102),(1111,p 0x195494a0890730d24420c2104),(617,p 0x2a992940f1ce61a2108),(494,p 0x5494a4294a)] ?_
  decide +kernel

theorem step45657 : Forces 13 101 9 [4,1,0,8,0,2,0,6,0,0,7,3] [] Required := by
  refine priced 9999 [(354,p 0x32c98941528e622414834618830c2),(354,p 0x32c94941324e622394824418820c2),(88,p 0x32b94941120e61e314824418820c2),(443,p 0x32b94941120e61a314824418820c2),(88,p 0x32a92941120e61a314824418818c2)] ?_
  decide +kernel

theorem step45658 : Forces 13 101 9 [4,1,0,0,8,2,0,6,0,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step45659 : Forces 13 101 9 [4,1,0,0,0,2,8,6,0,0,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step45660 : Forces 13 101 9 [4,1,0,0,0,2,0,6,8,0,7,3] [] Required := by
  refine priced 10004 [(429,p 0x32629231482a51cc4d134618830c2),(71,p 0x32629231482649cc44d34618828c2),(286,p 0x32629231482649cc44d24418820c2),(71,p 0x32629231482649cc3cd24418820c2),(179,p 0x3262922d482649cc34d24418820c2)] ?_
  decide +kernel

theorem step93764 : Forces 13 101 10 [4,1,0,0,0,2,0,6,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93765 : Forces 13 101 10 [4,1,9,0,0,2,0,6,0,8,7,3] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step93766 : Forces 13 101 10 [4,1,0,9,0,2,0,6,0,8,7,3] [] Required := by
  refine priced 10003 [(278,p 0xc98941528e622414834618830c2),(278,p 0xc96941324e622394824418820c2),(833,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step93767 : Forces 13 101 10 [4,1,0,0,9,2,0,6,0,8,7,3] [] Required := by
  refine priced 10004 [(667,p 0xc98941528e612729134618830c2),(333,p 0x5494a078e73091c318818c2),(333,p 0x94a478e73091c318818c2)] ?_
  decide +kernel

theorem step93768 : Forces 13 101 10 [4,1,0,0,0,2,9,6,0,8,7,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step93769 : Forces 13 101 10 [4,1,0,0,0,2,0,6,9,8,7,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step45661 : Forces 13 101 9 [4,1,0,0,0,2,0,6,0,8,7,3] [] Required := by
  refine splitGap ?_ step93764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93765⟩, step93766⟩, step93767⟩, True.intro⟩, step93768⟩, True.intro⟩, step93769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20103 : Forces 13 101 8 [4,1,0,0,0,2,0,6,0,0,7,3] [] Required := by
  refine splitGap ?_ step45655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45656⟩, step45657⟩, step45658⟩, True.intro⟩, step45659⟩, True.intro⟩, step45660⟩, step45661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9061 : Forces 13 101 7 [4,1,0,0,0,2,0,6,0,0,0,3] [] Required := by
  refine splitGap ?_ step20096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20097⟩, step20098⟩, step20099⟩, True.intro⟩, step20100⟩, True.intro⟩, step20101⟩, step20102⟩, step20103⟩, True.intro⟩
  decide +kernel

theorem step9062 : Forces 13 101 7 [4,1,0,0,0,2,0,0,6,0,0,3] [] Required := by
  refine priced 9997 [(222,p 0x1964c524cae51cc4cf34618830c2),(222,p 0x1964c524caa51cc4cf34618830c2),(223,p 0x1964c524aa641cc3cd24418820c2),(444,p 0x1964c5249a641cc3cd24418820c2),(222,p 0x195ca52499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step9063 : Forces 13 101 7 [4,1,0,0,0,2,0,0,0,6,0,3] [] Required := by
  refine priced 10000 [(217,p 0x19316a32caa51cc45134618830c2),(653,p 0x19316a32aa241cc3cd24418820c2),(217,p 0x19316a2eaa241cc3cd24418818c2),(217,p 0x19316a2e9a241cc3cd24418818c2),(218,p 0x19316a2e9a241cc3cd1c318818c2),(217,p 0x19316a2a9a241cc3491c318818c2),(218,p 0xb5ac4210)] ?_
  decide +kernel

theorem step20104 : Forces 13 101 8 [4,1,0,0,0,2,0,0,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20105 : Forces 13 101 8 [4,1,7,0,0,2,0,0,0,0,6,3] [] Required := by
  refine priced 5 [(1,p 0x32aa688e730d2c420c2104),(1,p 0x5534cf1ce61a2108)] ?_
  decide +kernel

theorem step20106 : Forces 13 101 8 [4,1,0,7,0,2,0,0,0,0,6,3] [] Required := by
  refine priced 9998 [(347,p 0x65965528e622414834618830c2),(139,p 0x6595d324e622394824418820c2),(417,p 0x65955320e61e314824418820c2),(416,p 0x6574d120e61e314824418820c2),(70,p 0xa5284210)] ?_
  decide +kernel

theorem step20107 : Forces 13 101 8 [4,1,0,0,7,2,0,0,0,0,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step20108 : Forces 13 101 8 [4,1,0,0,0,2,7,0,0,0,6,3] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step45662 : Forces 13 101 9 [4,1,0,0,0,2,0,7,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45663 : Forces 13 101 9 [4,1,8,0,0,2,0,7,0,0,6,3] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157489 : Forces 13 101 11 [4,1,0,8,0,2,0,7,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157490 : Forces 13 101 11 [4,1,10,8,0,2,0,7,0,0,6,3] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step157491 : Forces 13 101 11 [4,1,0,8,10,2,0,7,0,0,6,3] [] Required := by
  refine priced 9997 [(417,p 0x1964c4a0b92730939441c834618830c2),(416,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step157492 : Forces 13 101 11 [4,1,0,8,0,2,10,7,0,0,6,3] [] Required := by
  refine priced 10001 [(588,p 0x1964a4a04a4e252622394824418820c2),(588,p 0xcb24a5025271e314824418820c2),(589,p 0x65525281e314824418818c2)] ?_
  decide +kernel

theorem step157493 : Forces 13 101 11 [4,1,0,8,0,2,0,7,10,0,6,3] [] Required := by
  refine priced 10000 [(208,p 0x19314918a41324e622394834618830c2),(417,p 0x19314918a41324e62239482c518828c2),(625,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step240200 : Forces 13 101 12 [4,1,0,8,0,2,0,7,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240201 : Forces 13 101 12 [4,1,11,8,0,2,0,7,0,10,6,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step240202 : Forces 13 101 12 [4,1,0,8,11,2,0,7,0,10,6,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step335735 : Forces 13 101 13 [4,1,0,8,0,2,11,7,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step335736 : Forces 13 101 13 [4,1,12,8,0,2,11,7,0,10,6,3] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step335737 : Forces 13 101 13 [4,1,0,8,12,2,11,7,0,10,6,3] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step335738 : Forces 13 101 13 [4,1,0,8,0,2,11,7,12,10,6,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step240203 : Forces 13 101 12 [4,1,0,8,0,2,11,7,0,10,6,3] [] Required := by
  refine splitGap ?_ step335735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335736⟩, True.intro⟩, step335737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240204 : Forces 13 101 12 [4,1,0,8,0,2,0,7,11,10,6,3] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step157494 : Forces 13 101 11 [4,1,0,8,0,2,0,7,0,10,6,3] [] Required := by
  refine splitGap ?_ step240200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240201⟩, True.intro⟩, step240202⟩, True.intro⟩, step240203⟩, True.intro⟩, step240204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93770 : Forces 13 101 10 [4,1,0,8,0,2,0,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step157489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157490⟩, True.intro⟩, step157491⟩, True.intro⟩, step157492⟩, True.intro⟩, step157493⟩, step157494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45664 : Forces 13 101 9 [4,1,0,8,0,2,0,7,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step93770
  decide +kernel

theorem step45665 : Forces 13 101 9 [4,1,0,0,8,2,0,7,0,0,6,3] [] Required := by
  refine priced 10004 [(667,p 0x32c98941528e612729134618830c2),(666,p 0x174c94a078e73091c318818c2),(1334,p 0x5294)] ?_
  decide +kernel

theorem step45666 : Forces 13 101 9 [4,1,0,0,0,2,8,7,0,0,6,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c5a4c4d134618830c2),(555,p 0x195ca4a04a4e3cd24418820c2),(278,p 0x195494a04a4e3cd24418820c2),(556,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step45667 : Forces 13 101 9 [4,1,0,0,0,2,0,7,8,0,6,3] [] Required := by
  refine priced 9999 [(392,p 0x32629231482a51cc4cf34618830c2),(98,p 0x32629231482649cc44d34618830c2),(245,p 0x32629231482649cc3cd24418820c2),(343,p 0x32629229482649cc3cd24418820c2),(197,p 0x294a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step157495 : Forces 13 101 11 [4,1,0,0,0,2,0,7,0,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step157496 : Forces 13 101 11 [4,1,10,0,0,2,0,7,0,8,6,3] [] Required := by
  refine priced 9 [(1,p 0xc96941120e61e68841842082102),(2,p 0x12948f1ce61a2108),(1,p 0x2108)] ?_
  decide +kernel

theorem step240205 : Forces 13 101 12 [4,1,0,10,0,2,0,7,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240206 : Forces 13 101 12 [4,1,11,10,0,2,0,7,0,8,6,3] [] Required := by
  refine priced 9997 [(45,p 0x64c4a0b96731320a40e51862883142),(128,p 0x64c4a0b96731120a40c51862883142),(45,p 0x64c4a0a9473111ca40c51862883142),(21,p 0x1931282241cc4472903146),(12,p 0xc98941120e6223148),(145,p 0xc98941120e61e3148),(160,p 0xc94941120e61e3148),(780,p 0xb94941120e61e3148),(20,p 0xb92941120e61e3148),(140,p 0x16949120e61e3148),(66,p 0x4a52448398314a),(140,p 0x4a523c7398314a)] ?_
  decide +kernel

theorem step240207 : Forces 13 101 12 [4,1,0,10,11,2,0,7,0,8,6,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step335739 : Forces 13 101 13 [4,1,0,10,0,2,11,7,0,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step335740 : Forces 13 101 13 [4,1,12,10,0,2,11,7,0,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step335741 : Forces 13 101 13 [4,1,0,10,12,2,11,7,0,8,6,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step335742 : Forces 13 101 13 [4,1,0,10,0,2,11,7,12,8,6,3] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step240208 : Forces 13 101 12 [4,1,0,10,0,2,11,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step335739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335740⟩, True.intro⟩, step335741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240209 : Forces 13 101 12 [4,1,0,10,0,2,0,7,11,8,6,3] [] Required := by
  refine priced 9996 [(45,p 0x172ce62641483c618830c2),(128,p 0x172ce622414834618830c2),(45,p 0x1528e622394834618830c2),(21,p 0x1120e622394834418820c2),(12,p 0x1120e622314824418820c2),(907,p 0x1120e61e314824418820c2),(21,p 0x1120e61e314824318818c2),(317,p 0x1120e61e31481c318818c2),(66,p 0x448398314a1c318818c2),(140,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step157497 : Forces 13 101 11 [4,1,0,10,0,2,0,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step240205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240206⟩, True.intro⟩, step240207⟩, True.intro⟩, step240208⟩, True.intro⟩, step240209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240210 : Forces 13 101 12 [4,1,0,0,10,2,0,7,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step240211 : Forces 13 101 12 [4,1,11,0,10,2,0,7,0,8,6,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step240212 : Forces 13 101 12 [4,1,0,11,10,2,0,7,0,8,6,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step240213 : Forces 13 101 12 [4,1,0,0,10,2,11,7,0,8,6,3] [] Required := by
  refine priced 10000 [(3333,p 0x14948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step240214 : Forces 13 101 12 [4,1,0,0,10,2,0,7,11,8,6,3] [] Required := by
  refine priced 9996 [(45,p 0x172ce61272913c618830c2),(128,p 0x172ce610729134618830c2),(45,p 0x1528e610728f34618830c2),(21,p 0x1120e610728f34418820c2),(12,p 0x1120e610728d24418820c2),(907,p 0x1120e60e728d24418820c2),(21,p 0x1120e60e728d24318818c2),(317,p 0x1120e60e728d1c318818c2),(66,p 0x89073091c318818c2),(140,p 0x78e73091c318818c2)] ?_
  decide +kernel

theorem step157498 : Forces 13 101 11 [4,1,0,0,10,2,0,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step240210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240211⟩, step240212⟩, True.intro⟩, True.intro⟩, step240213⟩, True.intro⟩, step240214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157499 : Forces 13 101 11 [4,1,0,0,0,2,10,7,0,8,6,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step157500 : Forces 13 101 11 [4,1,0,0,0,2,0,7,10,8,6,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step93771 : Forces 13 101 10 [4,1,0,0,0,2,0,7,0,8,6,3] [] Required := by
  refine splitGap ?_ step157495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157496⟩, step157497⟩, step157498⟩, True.intro⟩, step157499⟩, True.intro⟩, step157500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45668 : Forces 13 101 9 [4,1,0,0,0,2,0,7,0,8,6,3] [] Required := by
  refine advance 10 12 ?_ step93771
  decide +kernel

theorem step20109 : Forces 13 101 8 [4,1,0,0,0,2,0,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step45662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45663⟩, step45664⟩, step45665⟩, True.intro⟩, step45666⟩, True.intro⟩, step45667⟩, step45668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45669 : Forces 13 101 9 [4,1,0,0,0,2,0,0,7,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45670 : Forces 13 101 9 [4,1,8,0,0,2,0,0,7,0,6,3] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step45671 : Forces 13 101 9 [4,1,0,8,0,2,0,0,7,0,6,3] [] Required := by
  refine priced 4999 [(139,p 0x32629265528e626414834618830c2),(46,p 0x32629265324e622394834618830c2),(278,p 0x32629255320e61e314824418820c2),(185,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step45672 : Forces 13 101 9 [4,1,0,0,8,2,0,0,7,0,6,3] [] Required := by
  refine priced 10003 [(444,p 0x32629265728e612728f34618830c2),(223,p 0x32629265324e612728f34618830c2),(666,p 0x3252924cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step45673 : Forces 13 101 9 [4,1,0,0,0,2,8,0,7,0,6,3] [] Required := by
  refine priced 100 [(3,p 0x32629264a41c520c4cf34618830c2),(5,p 0x3262924c941c4a0c3cd24418820c2),(1,p 0x3262924c941c420c3cd24418820c2),(5,p 0x3262924c941c420c3cd24418818c2),(1,p 0x14a508420314a1c318818c2)] ?_
  decide +kernel

theorem step45674 : Forces 13 101 9 [4,1,0,0,0,2,0,8,7,0,6,3] [] Required := by
  refine priced 9999 [(392,p 0x32629231482a51cc4cf34618830c2),(98,p 0x32629231482649cc44d34618830c2),(245,p 0x32629231482649cc3cd24418820c2),(343,p 0x32629229482649cc3cd24418820c2),(197,p 0x294a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step45675 : Forces 13 101 9 [4,1,0,0,0,2,0,0,7,8,6,3] [] Required := by
  refine priced 10001 [(484,p 0xba641cc3cf24418820c2),(161,p 0xba241cc3cd24418820c2),(161,p 0xaa241cc3cd24418820c2),(323,p 0xaa241cc3cd24418818c2),(323,p 0xaa239cc3cd24418818c2),(161,p 0x9a239cc3cd1c318818c2),(484,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20110 : Forces 13 101 8 [4,1,0,0,0,2,0,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step45669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45670⟩, step45671⟩, step45672⟩, True.intro⟩, step45673⟩, step45674⟩, True.intro⟩, step45675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20111 : Forces 13 101 8 [4,1,0,0,0,2,0,0,0,7,6,3] [] Required := by
  refine priced 5 [(1,p 0x2eaa241cc3cd24418818c2)] ?_
  decide +kernel

theorem step9064 : Forces 13 101 7 [4,1,0,0,0,2,0,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step20104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20105⟩, step20106⟩, step20107⟩, True.intro⟩, step20108⟩, step20109⟩, step20110⟩, step20111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3407 : Forces 13 101 6 [4,1,0,0,0,2,0,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step9056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9057⟩, step9058⟩, step9059⟩, True.intro⟩, step9060⟩, step9061⟩, step9062⟩, step9063⟩, step9064⟩, True.intro⟩
  decide +kernel

theorem step1021 : Forces 13 101 5 [4,1,0,0,0,2,0,0,0,0,0,3] [] Required := by
  refine advance 0 2 ?_ step3407
  decide +kernel

theorem step1022 : Forces 13 101 5 [0,1,4,0,0,2,0,0,0,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x32cb2aa649cc44d1883084109),(1,p 0x196534cf1ce61a4884187)] ?_
  decide +kernel

theorem step1023 : Forces 13 101 5 [0,1,0,4,0,2,0,0,0,0,0,3] [] Required := by
  refine priced 10000 [(161,p 0x32cb2caa51cc44829068c310d),(323,p 0x32cb2caa51cc44829068c3109),(161,p 0x32cb2aa641cc3c72904883109),(161,p 0x32cb29a641cc3c62904883109),(162,p 0x32cb29a241cc3c62904883109),(161,p 0x32cb29a241cc3462904883109),(161,p 0x32caa9a241cc3462904883109),(807,p 0x18b583)] ?_
  decide +kernel

theorem step1024 : Forces 13 101 5 [0,1,0,0,4,2,0,0,0,0,0,3] [] Required := by
  refine priced 10000 [(22,p 0x32cb2cb261cc30e52688e310f),(53,p 0x32cb2cae51cc28e52278e310f),(455,p 0x32cb2ca649cc24e51e68c310d),(553,p 0x32cb2aa241cc20e51a5863107),(209,p 0xcb2aa278e73073943863107),(112,p 0x19294a108405),(597,p 0x18b583),(3638,p 0x3)] ?_
  decide +kernel

theorem step1025 : Forces 13 101 5 [0,1,0,0,0,2,4,0,0,0,0,3] [] Required := by
  refine priced 10000 [(86,p 0x32cb2c98838c418ca68903111),(29,p 0x32cb2c98838c4189a68903111),(86,p 0x32cb2c98838c41899e78e310f),(891,p 0x32cb2992838841879a4883109),(431,p 0x196534c841c6963863107),(3621,p 0x3)] ?_
  decide +kernel

theorem step1026 : Forces 13 101 5 [0,1,0,0,0,2,0,4,0,0,0,3] [] Required := by
  refine priced 10001 [(455,p 0x32cb2625054a3988a268c310d),(170,p 0x32cb262504c939889a68c3109),(170,p 0x32cb262504c939889a4883109),(228,p 0x32caa4a504483986924883107),(227,p 0x32ca64a504483986923863107),(341,p 0xc94a505),(1136,p 0x16b585)] ?_
  decide +kernel

theorem step1027 : Forces 13 101 5 [0,1,0,0,0,2,0,0,4,0,0,3] [] Required := by
  refine priced 10005 [(308,p 0x32c98a4994c939899e68c310d),(77,p 0x32c98a4994c939889a68c3109),(461,p 0x32c98a4954c939879a4883109),(462,p 0x32c98a4934c839879a4883107),(25,p 0x32c98a4933c73986923863107),(129,p 0x32b94a4933c73986923863107),(230,p 0x18b583),(385,p 0x16b583)] ?_
  decide +kernel

theorem step1028 : Forces 13 101 5 [0,1,0,0,0,2,0,0,0,4,0,3] [] Required := by
  refine priced 6 [(1,p 0x3262d465544839889a4883109)] ?_
  decide +kernel

theorem step3408 : Forces 13 101 6 [0,1,0,0,0,2,0,0,0,0,4,3] [5] Required := by
  refine priced 18 [(1,p 0x196594c939889e58a310b),(1,p 0x196534c839879a4883109),(1,p 0x194d34473986963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step45676 : Forces 13 101 9 [5,1,0,0,0,2,0,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45677 : Forces 13 101 9 [5,1,8,0,0,2,0,0,0,0,4,3] [] Required := by
  refine priced 9998 [(444,p 0x65965324e62268c41862083102),(223,p 0x6594d320e61e68841842082102),(666,p 0x32ba6890730d24420c2104),(111,p 0x329a2890730d24420c2104),(1000,p 0x55344f1ce61a2108),(445,p 0x264210)] ?_
  decide +kernel

theorem step45678 : Forces 13 101 9 [5,1,0,8,0,2,0,0,0,0,4,3] [] Required := by
  refine priced 80 [(3,p 0x65965324e622394834618820c2),(1,p 0x65965324e622394824418820c2),(4,p 0x6594d320e61e314824418820c2),(4,p 0x6574d120e61e314824418818c2)] ?_
  decide +kernel

theorem step45679 : Forces 13 101 9 [5,1,0,0,8,2,0,0,0,0,4,3] [] Required := by
  refine priced 9999 [(265,p 0x65965324e612728f34618830c2),(89,p 0x65965324e612728f34618828c2),(265,p 0x65965324e610728d34618828c2),(797,p 0x6574d120e60e728d1c318818c2),(88,p 0x329a678e73091c318818c2),(89,p 0x2e9a278e73091c318818c2)] ?_
  decide +kernel

theorem step45680 : Forces 13 101 9 [5,1,0,0,0,2,8,0,0,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x6594c941c4a0c44d24418820c2),(1,p 0x6594c941c420c3cd24418818c2),(1,p 0x6554c841c420c3cd24418818c2)] ?_
  decide +kernel

theorem step93772 : Forces 13 101 10 [5,1,0,0,0,2,0,8,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93773 : Forces 13 101 10 [5,1,9,0,0,2,0,8,0,0,4,3] [] Required := by
  refine priced 100 [(8,p 0x32c98941324e62268c41862082102),(1,p 0x195494a0890730d24420c2104),(4,p 0x194c94a0890730d24420c2104),(2,p 0x32992941120e61a2108),(1,p 0x2e992941120e61a2108),(1,p 0x2e992940f1ce61a2108),(1,p 0xb92948f1ce61a2108)] ?_
  decide +kernel

theorem step157501 : Forces 13 101 11 [5,1,0,9,0,2,0,8,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157502 : Forces 13 101 11 [5,1,10,9,0,2,0,8,0,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step157503 : Forces 13 101 11 [5,1,0,9,10,2,0,8,0,0,4,3] [] Required := by
  refine priced 9997 [(417,p 0x1964c4a0b92730939441c834618830c2),(416,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step157504 : Forces 13 101 11 [5,1,0,9,0,2,10,8,0,0,4,3] [] Required := by
  refine priced 10001 [(588,p 0x1964a4a04a4e252622394824418820c2),(588,p 0xcb24a5025271e314824418820c2),(589,p 0x65525281e314824418818c2)] ?_
  decide +kernel

theorem step157505 : Forces 13 101 11 [5,1,0,9,0,2,0,8,10,0,4,3] [] Required := by
  refine priced 10000 [(208,p 0x19314918a41324e622394834618830c2),(417,p 0x19314918a41324e62239482c518828c2),(625,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step157506 : Forces 13 101 11 [5,1,0,9,0,2,0,8,0,10,4,3] [] Required := by
  refine priced 10000 [(1333,p 0xc94941120e61e314824418818c2),(667,p 0xa92941120e61e314824418818c2)] ?_
  decide +kernel

theorem step93774 : Forces 13 101 10 [5,1,0,9,0,2,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step157501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157502⟩, True.intro⟩, step157503⟩, True.intro⟩, step157504⟩, True.intro⟩, step157505⟩, step157506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93775 : Forces 13 101 10 [5,1,0,0,9,2,0,8,0,0,4,3] [] Required := by
  refine priced 10003 [(820,p 0x32c98941324e610728f34618820c2),(164,p 0x32b92941120e60e728d1c318818c2),(273,p 0x32a92941120e60e72891c318818c2),(54,p 0x195494a078e73091c318818c2),(164,p 0x324a523c739848e18c4)] ?_
  decide +kernel

theorem step93776 : Forces 13 101 10 [5,1,0,0,0,2,9,8,0,0,4,3] [] Required := by
  refine priced 9999 [(833,p 0x32c94940949c4a4c44f24418820c2),(834,p 0xca64a5034b1c318818c2),(833,p 0xba64a503491c318818c2)] ?_
  decide +kernel

theorem step93777 : Forces 13 101 10 [5,1,0,0,0,2,0,8,9,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x32629231482649cc44d34618820c2),(1,p 0x32629229482649cc44d24418820c2)] ?_
  decide +kernel

theorem step93778 : Forces 13 101 10 [5,1,0,0,0,2,0,8,0,9,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x1929282241cc3cd24418818c2),(1428,p 0x12948f1ce61a48e18c4)] ?_
  decide +kernel

theorem step45681 : Forces 13 101 9 [5,1,0,0,0,2,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step93772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93773⟩, step93774⟩, step93775⟩, True.intro⟩, step93776⟩, True.intro⟩, step93777⟩, step93778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93779 : Forces 13 101 10 [5,1,0,0,0,2,0,0,8,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93780 : Forces 13 101 10 [5,1,9,0,0,2,0,0,8,0,4,3] [] Required := by
  refine priced 10001 [(139,p 0x32629265324e62678c41862083102),(139,p 0x32629265324e62268c41862082902),(972,p 0x3262924d320e61e68841842082102),(833,p 0x5a944cf1ce61a2108)] ?_
  decide +kernel

theorem step93781 : Forces 13 101 10 [5,1,0,9,0,2,0,0,8,0,4,3] [] Required := by
  refine priced 10000 [(128,p 0x32629265728e626414834618830c2),(385,p 0x32629265324e622394834618820c2),(128,p 0x3262925d324e61e314824418820c2),(641,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step93782 : Forces 13 101 10 [5,1,0,0,9,2,0,0,8,0,4,3] [] Required := by
  refine priced 10000 [(531,p 0x32629265524e612728f34618830c2),(88,p 0x32629255324e610728d24418818c2),(487,p 0x3262924d320e60e728d24418818c2),(221,p 0x192d492678e73091c318818c2),(45,p 0x529444f1ce60e18c4)] ?_
  decide +kernel

theorem step93783 : Forces 13 101 10 [5,1,0,0,0,2,9,0,8,0,4,3] [] Required := by
  refine priced 9998 [(161,p 0x32629264c41c620c5533c718838c2),(162,p 0x32629254941c4a0c44d24418820c2),(887,p 0x3262924c941c420c3cd24418820c2),(161,p 0x3262924c941c420c3cd24418818c2),(242,p 0x421018a50e18c4)] ?_
  decide +kernel

theorem step93784 : Forces 13 101 10 [5,1,0,0,0,2,0,9,8,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x32629231482649cc44d34618820c2),(1,p 0x32629229482649cc44d24418820c2)] ?_
  decide +kernel

theorem step93785 : Forces 13 101 10 [5,1,0,0,0,2,0,0,8,9,4,3] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45682 : Forces 13 101 9 [5,1,0,0,0,2,0,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step93779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93780⟩, step93781⟩, step93782⟩, True.intro⟩, step93783⟩, step93784⟩, True.intro⟩, step93785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45683 : Forces 13 101 9 [5,1,0,0,0,2,0,0,0,8,4,3] [] Required := by
  refine priced 5 [(1,p 0x329a241cc3cd24418818c2)] ?_
  decide +kernel

theorem step20112 : Forces 13 101 8 [5,1,0,0,0,2,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step45676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45677⟩, step45678⟩, step45679⟩, True.intro⟩, step45680⟩, step45681⟩, step45682⟩, step45683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9065 : Forces 13 101 7 [5,1,0,0,0,2,0,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step20112
  decide +kernel

theorem step3409 : Forces 13 101 6 [5,1,0,0,0,2,0,0,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step9065
  decide +kernel

theorem step3410 : Forces 13 101 6 [0,1,5,0,0,2,0,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f14830a410b),(1,p 0xcb29a641cc3cd1083084109),(1,p 0x194d344739868a4207),(6,p 0x3)] ?_
  decide +kernel

theorem step3411 : Forces 13 101 6 [0,1,0,5,0,2,0,0,0,0,4,3] [] Required := by
  refine priced 10002 [(471,p 0xcb2cae49cc44829068a310b),(117,p 0xcb2ba641cc3c729058a3109),(118,p 0xcb29a641cc3c72905883109),(118,p 0xcb29a641cc3c62904883109),(117,p 0xcb29a241cc3c62904883109),(353,p 0xcae9a241cc3462904883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step3412 : Forces 13 101 6 [0,1,0,0,5,2,0,0,0,0,4,3] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step3413 : Forces 13 101 6 [0,1,0,0,0,2,5,0,0,0,4,3] [] Required := by
  refine collision 5 7 10 12 7 ?_
  decide +kernel

theorem step3414 : Forces 13 101 6 [0,1,0,0,0,2,0,5,0,0,4,3] [] Required := by
  refine priced 10002 [(335,p 0xcb262504c93988a268c310d),(104,p 0xcb262504c939889a6883109),(335,p 0xcb262504c939889a4883109),(105,p 0xcb2625044839889a4883109),(167,p 0xcaa4a5044839869a4883109),(126,p 0xca64a5044839869a4863107),(334,p 0xca64a504483986923863107),(42,p 0x14a505),(230,p 0x5),(3222,p 0x3)] ?_
  decide +kernel

theorem step3415 : Forces 13 101 6 [0,1,0,0,0,2,0,0,5,0,4,3] [] Required := by
  refine priced 10002 [(441,p 0xc98a4994c939899e68c3109),(147,p 0xc98a4994c939879a4883109),(687,p 0xc98a4934c839879a4883109),(49,p 0xc98a4933c739879a3863107),(147,p 0x1529492678e73062943863107),(3823,p 0x3)] ?_
  decide +kernel

theorem step3416 : Forces 13 101 6 [0,1,0,0,0,2,0,0,0,5,4,3] [] Required := by
  refine priced 9998 [(45,p 0x6595cb3989a278c310d),(128,p 0x6595cb3988a268c310d),(45,p 0x65954a39889e68c310d),(21,p 0x65944839889e6883109),(12,p 0x65944839889a4883109),(145,p 0x65944839879a4883109),(160,p 0x65544839879a4883109),(602,p 0x5d544839879a4883109),(21,p 0x5d544839879a4863107),(157,p 0x5d544839879a3863107),(20,p 0x5d344839879a3863107),(140,p 0x5d144839879a3863107),(66,p 0x4d14483986923863107),(140,p 0x4d13c73986923863107),(3298,p 0x3)] ?_
  decide +kernel

theorem step1029 : Forces 13 101 5 [0,1,0,0,0,2,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step3408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step3409⟩, True.intro⟩, step3410⟩, step3411⟩, step3412⟩, True.intro⟩, step3413⟩, step3414⟩, step3415⟩, step3416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213 : Forces 13 101 4 [0,1,0,0,0,2,0,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step1020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step1021⟩, True.intro⟩, step1022⟩, step1023⟩, step1024⟩, True.intro⟩, step1025⟩, step1026⟩, step1027⟩, step1028⟩, step1029⟩, True.intro⟩
  decide +kernel

theorem step214 : Forces 13 101 4 [0,1,0,0,0,0,2,0,0,0,0,0] [3] Required := by
  refine priced 18 [(1,p 0x1965965925072689e58a310b),(1,p 0x1965965325072279a4883109),(1,p 0x196594d321071e6963863107),(6,p 0x18c603)] ?_
  decide +kernel

theorem step215 : Forces 13 101 4 [3,1,0,0,0,0,2,0,0,0,0,0] [] Required := by
  refine priced 10001 [(714,p 0xcb2cb2b94839344f2c518828c2),(715,p 0xcb2cae99083913cb24418818c2),(1428,p 0x325ad6),(3572,p 0x6318)] ?_
  decide +kernel

theorem step216 : Forces 13 101 4 [0,1,3,0,0,0,2,0,0,0,0,0] [] Required := by
  refine priced 18 [(1,p 0xcb2cb2c92839344f14830a410b),(1,p 0xcb2cb299283913cd1083084109),(1,p 0x196594d321071e68a4207),(6,p 0x18c603)] ?_
  decide +kernel

end Pure13L101
