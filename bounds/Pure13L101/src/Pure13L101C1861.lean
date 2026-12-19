import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9085 : Forces 13 101 7 [3,1,0,0,0,5,0,0,0,0,2,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca649cc44f2c518828c2),(1,p 0x64c62ccb29a641cc3cd24418820c2),(1,p 0x64c62cca69a239cc34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step9086 : Forces 13 101 7 [3,1,6,0,0,5,0,0,0,0,2,0] [] Required := by
  refine priced 18 [(1,p 0x32631665965324e62278a41852082902),(1,p 0x3263166594d320e61e68841842082102),(1,p 0x3263166534d11ce61a2908),(6,p 0x6318)] ?_
  decide +kernel

theorem step9087 : Forces 13 101 7 [3,1,0,6,0,5,0,0,0,0,2,0] [] Required := by
  refine priced 10002 [(471,p 0x32631665965724e622414834518828c2),(117,p 0x3263166595d320e61e39482c518820c2),(118,p 0x3263166594d320e61e39482c418820c2),(118,p 0x3263166594d320e61e314824418820c2),(117,p 0x3263166594d120e61e314824418820c2),(353,p 0x3263166574d120e61a314824418820c2),(1177,p 0x326316),(2353,p 0x6318)] ?_
  decide +kernel

theorem step9088 : Forces 13 101 7 [3,1,0,0,6,5,0,0,0,0,2,0] [] Required := by
  refine priced 10000 [(294,p 0x32631665965524e612728f34518828c2),(294,p 0x3263166595d320e610728f2c518828c2),(294,p 0x3263166595d320e610728d2c518828c2),(589,p 0x3263166554d11ce60e728b1c318818c2),(3823,p 0x6318)] ?_
  decide +kernel

theorem step9089 : Forces 13 101 7 [3,1,0,0,0,5,6,0,0,0,2,0] [] Required := by
  refine priced 10006 [(152,p 0x32631665964b41c520c4d13c718838c2),(454,p 0x3263166594c941c4a0c44d24418820c2),(227,p 0x3263166594c941c420c3cd24418820c2),(455,p 0x3263166574c941c420c3cd24418820c2),(227,p 0x3263166574c841c420c3cb1c318818c2),(76,p 0x19318b329a6420e34b1c318818c2),(454,p 0xc6305294)] ?_
  decide +kernel

theorem step9090 : Forces 13 101 7 [3,1,0,0,0,5,0,6,0,0,2,0] [] Required := by
  refine priced 10000 [(62,p 0x32631665931283259cc4d134618830c2),(370,p 0x32631665931282e51cc4cf34618830c2),(679,p 0x32631665729282241cc3cd24418820c2),(62,p 0x32631665325282241cc3491c318818c2),(123,p 0x3263165d325282239cc3491c318818c2),(62,p 0xc98c59725292239cc3491c318818c2),(62,p 0xc6305294)] ?_
  decide +kernel

theorem step9091 : Forces 13 101 7 [3,1,0,0,0,5,0,0,6,0,2,0] [] Required := by
  refine priced 10002 [(441,p 0x32631664c524ca649cc4cf34618820c2),(147,p 0x32631664c524ca649cc3cd24418820c2),(687,p 0x32631664c5249a641cc3cd24418820c2),(49,p 0x32631664c52499e39cc3cd1c318818c2),(147,p 0x64c62ca94a4933c7398314a1c318818c2),(3823,p 0x6318)] ?_
  decide +kernel

theorem step9092 : Forces 13 101 7 [3,1,0,0,0,5,0,0,0,6,2,0] [] Required := by
  refine priced 9997 [(45,p 0x326316318a32cae59cc4d13c618830c2),(128,p 0x326316318a32cae59cc45134618830c2),(45,p 0x326316318a32caa51cc44f34618830c2),(21,p 0x326316318a32ca241cc44f34418820c2),(12,p 0x326316318a32ca241cc44d24418820c2),(145,p 0x326316318a32ca241cc3cd24418820c2),(160,p 0x326316318a32aa241cc3cd24418820c2),(602,p 0x326316318a2eaa241cc3cd24418820c2),(21,p 0x326316318a2eaa241cc3cd24318818c2),(157,p 0x326316318a2eaa241cc3cd1c318818c2),(20,p 0x326316318a2e9a241cc3cd1c318818c2),(140,p 0x326316318a2e8a241cc3cd1c318818c2),(66,p 0x326316318a268a241cc3491c318818c2),(140,p 0x326316318a2689e39cc3491c318818c2),(3298,p 0x6318)] ?_
  decide +kernel

theorem step20162 : Forces 13 101 8 [3,1,0,0,0,5,0,0,0,0,2,6] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20163 : Forces 13 101 8 [3,1,7,0,0,5,0,0,0,0,2,6] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

theorem step20164 : Forces 13 101 8 [3,1,0,7,0,5,0,0,0,0,2,6] [] Required := by
  refine priced 9998 [(347,p 0x65965528e622414834618830c2),(139,p 0x6595d324e622394824418820c2),(417,p 0x65955320e61e314824418820c2),(416,p 0x6574d120e61e314824418820c2),(70,p 0xa5284210)] ?_
  decide +kernel

theorem step20165 : Forces 13 101 8 [3,1,0,0,7,5,0,0,0,0,2,6] [] Required := by
  refine priced 10000 [(152,p 0x65965724e612729134618830c2),(151,p 0x65965524e612728f34618830c2),(303,p 0x65965524e610728f34618830c2),(152,p 0x6574d11ce60e728d1c318818c2),(454,p 0x6554d11ce60e728b1c318818c2),(303,p 0x32aa688e730b1c318818c2)] ?_
  decide +kernel

theorem step20166 : Forces 13 101 8 [3,1,0,0,0,5,7,0,0,0,2,6] [] Required := by
  refine priced 200 [(3,p 0x65964c41c5a0c4d13c718838c2),(1,p 0x65964c41c5a0c4d134618828c2),(20,p 0x6594c941c420c3cd24418820c2),(8,p 0x6534c841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step93823 : Forces 13 101 10 [3,1,0,0,0,5,0,7,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93824 : Forces 13 101 10 [3,1,9,0,0,5,0,7,0,0,2,6] [] Required := by
  refine priced 100 [(8,p 0x32c98941324e62268c41862082102),(1,p 0x195494a0890730d24420c2104),(4,p 0x194c94a0890730d24420c2104),(2,p 0x32992941120e61a2108),(1,p 0x2e992941120e61a2108),(1,p 0x2e992940f1ce61a2108),(1,p 0xb92948f1ce61a2108)] ?_
  decide +kernel

theorem step157575 : Forces 13 101 11 [3,1,0,9,0,5,0,7,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157576 : Forces 13 101 11 [3,1,10,9,0,5,0,7,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step157577 : Forces 13 101 11 [3,1,0,9,10,5,0,7,0,0,2,6] [] Required := by
  refine priced 9997 [(417,p 0x1964c4a0b92730939441c834618830c2),(416,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step157578 : Forces 13 101 11 [3,1,0,9,0,5,10,7,0,0,2,6] [] Required := by
  refine priced 9996 [(333,p 0x1964c4a0624e2d2626414834618830c2),(334,p 0xcb24a5025271e314824418820c2),(666,p 0x65725281e314824418820c2)] ?_
  decide +kernel

theorem step157579 : Forces 13 101 11 [3,1,0,9,0,5,0,7,10,0,2,6] [] Required := by
  refine priced 10000 [(208,p 0x19314918a41324e622394834618830c2),(417,p 0x19314918a41324e62239482c518828c2),(625,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step157580 : Forces 13 101 11 [3,1,0,9,0,5,0,7,0,10,2,6] [] Required := by
  refine priced 10002 [(278,p 0xc98941724e622414834618830c2),(555,p 0xc96941320e622314824418820c2),(556,p 0xb92941120e61e314824418820c2)] ?_
  decide +kernel

theorem step93825 : Forces 13 101 10 [3,1,0,9,0,5,0,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step157575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157576⟩, True.intro⟩, step157577⟩, True.intro⟩, step157578⟩, True.intro⟩, step157579⟩, step157580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157581 : Forces 13 101 11 [3,1,0,0,9,5,0,7,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step157582 : Forces 13 101 11 [3,1,10,0,9,5,0,7,0,0,2,6] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step157583 : Forces 13 101 11 [3,1,0,10,9,5,0,7,0,0,2,6] [] Required := by
  refine priced 9997 [(417,p 0x1964c4a0b92730939441c834618830c2),(416,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step157584 : Forces 13 101 11 [3,1,0,0,9,5,10,7,0,0,2,6] [] Required := by
  refine priced 9999 [(392,p 0x1964c4a0624e2d261292933c718838c2),(196,p 0x657252812938d1c318818c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step157585 : Forces 13 101 11 [3,1,0,0,9,5,0,7,10,0,2,6] [] Required := by
  refine priced 10002 [(435,p 0x19314918a41724e612728f34618830c2),(435,p 0x19314918a41324e610728d2c518820c2),(108,p 0x19314916a41324e610728d24418820c2),(218,p 0xb52878e73091c318818c2)] ?_
  decide +kernel

theorem step240265 : Forces 13 101 12 [3,1,0,0,9,5,0,7,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step240266 : Forces 13 101 12 [3,1,11,0,9,5,0,7,0,10,2,6] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step240267 : Forces 13 101 12 [3,1,0,11,9,5,0,7,0,10,2,6] [] Required := by
  refine priced 9997 [(278,p 0x64c4a0b94730939441c834618830c2),(555,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step240268 : Forces 13 101 12 [3,1,0,0,9,5,11,7,0,10,2,6] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step240269 : Forces 13 101 12 [3,1,0,0,9,5,0,7,11,10,2,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step157586 : Forces 13 101 11 [3,1,0,0,9,5,0,7,0,10,2,6] [] Required := by
  refine splitGap ?_ step240265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240266⟩, step240267⟩, True.intro⟩, True.intro⟩, step240268⟩, True.intro⟩, step240269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93826 : Forces 13 101 10 [3,1,0,0,9,5,0,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step157581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157582⟩, step157583⟩, True.intro⟩, True.intro⟩, step157584⟩, True.intro⟩, step157585⟩, step157586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93827 : Forces 13 101 10 [3,1,0,0,0,5,9,7,0,0,2,6] [] Required := by
  refine priced 9999 [(196,p 0x32c98940c49c5a4c4d134618830c2),(196,p 0x32c96940949c4a4c44f24418820c2),(784,p 0x195c94a04a4e3cd24418820c2),(589,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step93828 : Forces 13 101 10 [3,1,0,0,0,5,0,7,9,0,2,6] [] Required := by
  refine priced 10001 [(571,p 0x32629231482649cc44f2c518828c2),(286,p 0x32629231482649cc44d2c518820c2),(286,p 0x1931492641cc3cd24418820c2),(286,p 0x2d4a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step93829 : Forces 13 101 10 [3,1,0,0,0,5,0,7,0,9,2,6] [] Required := by
  refine priced 10001 [(370,p 0x192d282641cc44d24418820c2),(371,p 0x192d282241cc3cd24418820c2),(1111,p 0x1725282241cc3cd24418818c2)] ?_
  decide +kernel

theorem step45762 : Forces 13 101 9 [3,1,0,0,0,5,0,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step93823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93824⟩, step93825⟩, step93826⟩, True.intro⟩, step93827⟩, True.intro⟩, step93828⟩, step93829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20167 : Forces 13 101 8 [3,1,0,0,0,5,0,7,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step45762
  decide +kernel

theorem step20168 : Forces 13 101 8 [3,1,0,0,0,5,0,0,7,0,2,6] [] Required := by
  refine priced 125 [(1,p 0x64c524cae49cc4cf34618830c2),(2,p 0x64c524caa49cc4cf34618830c2),(1,p 0x64c524caa49cc4cf34618828c2),(4,p 0x64c524ba649cc3cd24418820c2),(8,p 0x64c5249a641cc3cd24418820c2),(2,p 0xb52899e39cc3491c318818c2),(6,p 0x294a)] ?_
  decide +kernel

theorem step20169 : Forces 13 101 8 [3,1,0,0,0,5,0,0,0,7,2,6] [] Required := by
  refine priced 9 [(1,p 0x32ba241cc3cd24418820c2),(1,p 0x2a8a239cc34b1c318818c2),(1,p 0x111ce7162108)] ?_
  decide +kernel

theorem step9093 : Forces 13 101 7 [3,1,0,0,0,5,0,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step20162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20163⟩, step20164⟩, step20165⟩, True.intro⟩, step20166⟩, step20167⟩, step20168⟩, step20169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3432 : Forces 13 101 6 [3,1,0,0,0,5,0,0,0,0,2,0] [] Required := by
  refine splitGap ?_ step9085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9086⟩, step9087⟩, step9088⟩, True.intro⟩, step9089⟩, step9090⟩, step9091⟩, step9092⟩, True.intro⟩, step9093⟩
  decide +kernel

theorem step9094 : Forces 13 101 7 [3,1,0,0,0,0,5,0,0,0,2,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2c92839344f2c518828c2),(1,p 0x64c62ccb299283913cd24418820c2),(1,p 0x64c62cca6990838f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step9095 : Forces 13 101 7 [3,1,6,0,0,0,5,0,0,0,2,0] [] Required := by
  refine priced 18 [(1,p 0x32631665964941c9a278a41852082902),(1,p 0x3263166594c941c89e68841842082102),(1,p 0x3263166534c841c79a2908),(6,p 0x6318)] ?_
  decide +kernel

theorem step9096 : Forces 13 101 7 [3,1,0,6,0,0,5,0,0,0,2,0] [] Required := by
  refine priced 10002 [(471,p 0x32631665964b41c9a2414834518828c2),(117,p 0x3263166595c941c89e39482c518820c2),(118,p 0x3263166594c941c89e39482c418820c2),(118,p 0x3263166594c941c89e314824418820c2),(117,p 0x3263166594c841c89e314824418820c2),(353,p 0x3263166574c841c89a314824418820c2),(1177,p 0x326316),(2353,p 0x6318)] ?_
  decide +kernel

theorem step9097 : Forces 13 101 7 [3,1,0,0,6,0,5,0,0,0,2,0] [] Required := by
  refine priced 10000 [(294,p 0x32631665964a41c992628f34518828c2),(294,p 0x3263166595c941c890628f2c518828c2),(294,p 0x3263166595c941c890628d2c518828c2),(589,p 0x3263166554c841c78e628b1c318818c2),(3823,p 0x6318)] ?_
  decide +kernel

theorem step9098 : Forces 13 101 7 [3,1,0,0,0,6,5,0,0,0,2,0] [] Required := by
  refine priced 10006 [(152,p 0x32631665964b41c520c4d13c718838c2),(454,p 0x3263166594c941c4a0c44d24418820c2),(227,p 0x3263166594c941c420c3cd24418820c2),(455,p 0x3263166574c941c420c3cd24418820c2),(227,p 0x3263166574c841c420c3cb1c318818c2),(76,p 0x19318b329a6420e34b1c318818c2),(454,p 0xc6305294)] ?_
  decide +kernel

theorem step9099 : Forces 13 101 7 [3,1,0,0,0,0,5,6,0,0,2,0] [] Required := by
  refine priced 10001 [(27,p 0x32631665931281893974d144818838c2),(110,p 0x32631665931281893974d134618830c2),(685,p 0x3263166592d2814939344f2c518828c2),(137,p 0x32631665525281293913cb24418820c2),(411,p 0x64c62cb92948f2c91c318818c2)] ?_
  decide +kernel

theorem step9100 : Forces 13 101 7 [3,1,0,0,0,0,5,0,6,0,2,0] [] Required := by
  refine priced 10001 [(435,p 0x32631664c524c9483934cf34618828c2),(217,p 0x32631664c524a9283933cd2c518820c2),(218,p 0x32631664c524a9283933cd24418820c2),(434,p 0x32631664c524992838f3cb24418818c2),(3479,p 0x6318)] ?_
  decide +kernel

theorem step9101 : Forces 13 101 7 [3,1,0,0,0,0,5,0,0,6,2,0] [] Required := by
  refine priced 10000 [(588,p 0x326316318a32c94839144f2c518820c2),(588,p 0x326316318a2ea9083913cd24418820c2),(589,p 0x326316318a2a890838f34b1c318818c2),(3529,p 0x6318)] ?_
  decide +kernel

theorem step20170 : Forces 13 101 8 [3,1,0,0,0,0,5,0,0,0,2,6] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step20171 : Forces 13 101 8 [3,1,7,0,0,0,5,0,0,0,2,6] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

theorem step20172 : Forces 13 101 8 [3,1,0,7,0,0,5,0,0,0,2,6] [] Required := by
  refine priced 9999 [(128,p 0x65964b41c9a241482c518828c2),(385,p 0x6595ca41c8a239482c518828c2),(192,p 0x65954941c89e394824418820c2),(128,p 0x65754941c89e314824418820c2),(577,p 0x6574c941c89e314824418820c2),(64,p 0x5a9421081a294a)] ?_
  decide +kernel

theorem step93830 : Forces 13 101 10 [3,1,0,0,7,0,5,0,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step93831 : Forces 13 101 10 [3,1,9,0,7,0,5,0,0,0,2,6] [] Required := by
  refine priced 20 [(2,p 0x32ca64a0e44831458a41852082102),(1,p 0x1965325071e398a2c420c2104),(2,p 0xaa689083873182108)] ?_
  decide +kernel

theorem step93832 : Forces 13 101 10 [3,1,0,9,7,0,5,0,0,0,2,6] [] Required := by
  refine priced 10000 [(741,p 0x32cb24a0e4c831439882c518828c2),(370,p 0x32caa4a0e44831439882c518828c2),(370,p 0xa528318c)] ?_
  decide +kernel

theorem step93833 : Forces 13 101 10 [3,1,0,0,7,9,5,0,0,0,2,6] [] Required := by
  refine priced 10000 [(833,p 0x32cae4a0e250610828f2c518828c2),(417,p 0xcae990838b1c318818c2),(417,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step93834 : Forces 13 101 10 [3,1,0,0,7,0,5,9,0,0,2,6] [] Required := by
  refine priced 9999 [(833,p 0x32c96940a49c990628f2c518828c2),(834,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step93835 : Forces 13 101 10 [3,1,0,0,7,0,5,0,9,0,2,6] [] Required := by
  refine priced 40 [(1,p 0x3262925ca41c990628f2c518828c2),(2,p 0x3262925c941c990628f2c518828c2),(1,p 0x325a924c941c88e628b24418818c2),(1,p 0x325a924c941c78e628b24418818c2),(1,p 0x325a924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step93836 : Forces 13 101 10 [3,1,0,0,7,0,5,0,0,9,2,6] [] Required := by
  refine priced 9999 [(294,p 0x1964b41c990628f2c518828c2),(588,p 0x1954a41c890628f2c518820c2),(883,p 0x1544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step45763 : Forces 13 101 9 [3,1,0,0,7,0,5,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step93830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93831⟩, step93832⟩, True.intro⟩, step93833⟩, True.intro⟩, step93834⟩, step93835⟩, step93836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20173 : Forces 13 101 8 [3,1,0,0,7,0,5,0,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step45763
  decide +kernel

theorem step20174 : Forces 13 101 8 [3,1,0,0,0,7,5,0,0,0,2,6] [] Required := by
  refine priced 200 [(3,p 0x65964c41c5a0c4d13c718838c2),(1,p 0x65964c41c5a0c4d134618828c2),(20,p 0x6594c941c420c3cd24418820c2),(8,p 0x6534c841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step20175 : Forces 13 101 8 [3,1,0,0,0,0,5,7,0,0,2,6] [] Required := by
  refine priced 9999 [(588,p 0x65931281693934512c518828c2),(588,p 0x65525281293913cb24418818c2),(589,p 0xb92948f2cb1c318818c2)] ?_
  decide +kernel

theorem step20176 : Forces 13 101 8 [3,1,0,0,0,0,5,0,7,0,2,6] [] Required := by
  refine priced 20 [(1,p 0x64c524b94839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0x64b52499283913cb24418818c2)] ?_
  decide +kernel

theorem step20177 : Forces 13 101 8 [3,1,0,0,0,0,5,0,0,7,2,6] [] Required := by
  refine priced 10002 [(385,p 0x32c96839144f2c518828c2),(769,p 0x3299283913cd24418820c2),(384,p 0x26990838f34b1c318818c2),(385,p 0x1344841c79a58e18c4)] ?_
  decide +kernel

theorem step9102 : Forces 13 101 7 [3,1,0,0,0,0,5,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step20170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20171⟩, step20172⟩, step20173⟩, step20174⟩, True.intro⟩, step20175⟩, step20176⟩, step20177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3433 : Forces 13 101 6 [3,1,0,0,0,0,5,0,0,0,2,0] [] Required := by
  refine splitGap ?_ step9094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9095⟩, step9096⟩, step9097⟩, step9098⟩, True.intro⟩, step9099⟩, step9100⟩, step9101⟩, True.intro⟩, step9102⟩
  decide +kernel

theorem step9103 : Forces 13 101 7 [3,1,0,0,0,0,0,5,0,0,2,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb262504d344f2c518828c2),(1,p 0x64c62ccb24a504d13cd24418820c2),(1,p 0x64c62cca64a5044f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step9104 : Forces 13 101 7 [3,1,6,0,0,0,0,5,0,0,2,0] [] Required := by
  refine priced 18 [(1,p 0x3263166593128269a278a41852082902),(1,p 0x32631665925282689e68841842082102),(1,p 0x32631665325282279a2908),(6,p 0x6318)] ?_
  decide +kernel

theorem step9105 : Forces 13 101 7 [3,1,0,6,0,0,0,5,0,0,2,0] [] Required := by
  refine priced 10002 [(471,p 0x32631665931282e9a2414834518828c2),(117,p 0x3263166592d282689e39482c518820c2),(118,p 0x32631665925282689e39482c418820c2),(118,p 0x32631665925282689e314824418820c2),(117,p 0x32631665925282289e314824418820c2),(353,p 0x32631665725282289a314824418820c2),(1177,p 0x326316),(2353,p 0x6318)] ?_
  decide +kernel

theorem step9106 : Forces 13 101 7 [3,1,0,0,6,0,0,5,0,0,2,0] [] Required := by
  refine priced 10000 [(833,p 0x326316659312826990628f2c518828c2),(834,p 0x32631665325282278c628b1c318818c2),(3333,p 0x6318)] ?_
  decide +kernel

theorem step9107 : Forces 13 101 7 [3,1,0,0,0,6,0,5,0,0,2,0] [] Required := by
  refine priced 10000 [(62,p 0x32631665931283259cc4d134618830c2),(370,p 0x32631665931282e51cc4cf34618830c2),(679,p 0x32631665729282241cc3cd24418820c2),(62,p 0x32631665325282241cc3491c318818c2),(123,p 0x3263165d325282239cc3491c318818c2),(62,p 0xc98c59725292239cc3491c318818c2),(62,p 0xc6305294)] ?_
  decide +kernel

theorem step9108 : Forces 13 101 7 [3,1,0,0,0,0,6,5,0,0,2,0] [] Required := by
  refine priced 10001 [(27,p 0x32631665931281893974d144818838c2),(110,p 0x32631665931281893974d134618830c2),(685,p 0x3263166592d2814939344f2c518828c2),(137,p 0x32631665525281293913cb24418820c2),(411,p 0x64c62cb92948f2c91c318818c2)] ?_
  decide +kernel

theorem step9109 : Forces 13 101 7 [3,1,0,0,0,0,0,5,6,0,2,0] [] Required := by
  refine priced 10001 [(435,p 0x32631664c52462905534cf34618828c2),(217,p 0x32631664c52452904d33cd2c518820c2),(218,p 0x32631664c52452904d33cd24418820c2),(434,p 0x19318b3262924cf3cb24418818c2),(3479,p 0x6318)] ?_
  decide +kernel

theorem step9110 : Forces 13 101 7 [3,1,0,0,0,0,0,5,0,6,2,0] [] Required := by
  refine priced 10000 [(588,p 0x326316318a32625055144f2c518820c2),(588,p 0x326316318a2e52504513cd24418820c2),(589,p 0xc98c58c628525244f34b1c318818c2),(3529,p 0x6318)] ?_
  decide +kernel

theorem step20178 : Forces 13 101 8 [3,1,0,0,0,0,0,5,0,0,2,6] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step20179 : Forces 13 101 8 [3,1,7,0,0,0,0,5,0,0,2,6] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

theorem step20180 : Forces 13 101 8 [3,1,0,7,0,0,0,5,0,0,2,6] [] Required := by
  refine priced 10001 [(667,p 0x65931282a9a241482c518828c2),(666,p 0x65725282289a314824418820c2)] ?_
  decide +kernel

theorem step20181 : Forces 13 101 8 [3,1,0,0,7,0,0,5,0,0,2,6] [] Required := by
  refine priced 10000 [(327,p 0x65931282e992629134618830c2),(261,p 0x65931282a990628d2c518828c2),(196,p 0x6592d2826890628d2c518828c2),(654,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step93837 : Forces 13 101 10 [3,1,0,0,0,7,0,5,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93838 : Forces 13 101 10 [3,1,9,0,0,7,0,5,0,0,2,6] [] Required := by
  refine priced 10002 [(333,p 0x32c98941324e62268c41862083102),(334,p 0x32c98941324e62268a41852082102),(444,p 0x32a92941120e61a58841842082102),(889,p 0x2e99294111ce61a2108),(222,p 0x2e4a521ce7162108)] ?_
  decide +kernel

theorem step157587 : Forces 13 101 11 [3,1,0,9,0,7,0,5,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157588 : Forces 13 101 11 [3,1,10,9,0,7,0,5,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step157589 : Forces 13 101 11 [3,1,0,9,10,7,0,5,0,0,2,6] [] Required := by
  refine priced 9997 [(417,p 0x1964c4a0b92730939441c834618830c2),(416,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step157590 : Forces 13 101 11 [3,1,0,9,0,7,10,5,0,0,2,6] [] Required := by
  refine priced 10002 [(385,p 0x1964c4a05a4e252622414834618828c2),(769,p 0xcae525025271e314824418820c2),(384,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step157591 : Forces 13 101 11 [3,1,0,9,0,7,0,5,10,0,2,6] [] Required := by
  refine priced 10000 [(208,p 0x19314918a41324e622394834618830c2),(417,p 0x19314918a41324e62239482c518828c2),(625,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step240270 : Forces 13 101 12 [3,1,0,9,0,7,0,5,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240271 : Forces 13 101 12 [3,1,11,9,0,7,0,5,0,10,2,6] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step240272 : Forces 13 101 12 [3,1,0,9,11,7,0,5,0,10,2,6] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step240273 : Forces 13 101 12 [3,1,0,9,0,7,11,5,0,10,2,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step240274 : Forces 13 101 12 [3,1,0,9,0,7,0,5,11,10,2,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157592 : Forces 13 101 11 [3,1,0,9,0,7,0,5,0,10,2,6] [] Required := by
  refine splitGap ?_ step240270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240271⟩, True.intro⟩, step240272⟩, True.intro⟩, step240273⟩, True.intro⟩, step240274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93839 : Forces 13 101 10 [3,1,0,9,0,7,0,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step157587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157588⟩, True.intro⟩, step157589⟩, True.intro⟩, step157590⟩, True.intro⟩, step157591⟩, step157592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93840 : Forces 13 101 10 [3,1,0,0,9,7,0,5,0,0,2,6] [] Required := by
  refine priced 9999 [(833,p 0x32c98941324e610728f2c518828c2),(834,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step93841 : Forces 13 101 10 [3,1,0,0,0,7,9,5,0,0,2,6] [] Required := by
  refine priced 9999 [(196,p 0x32c98940c49c5a4c4d134618830c2),(196,p 0x32c96940949c4a4c44f24418820c2),(784,p 0x195c94a04a4e3cd24418820c2),(589,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step93842 : Forces 13 101 10 [3,1,0,0,0,7,0,5,9,0,2,6] [] Required := by
  refine priced 10001 [(571,p 0x32629231482649cc44f2c518828c2),(286,p 0x32629231482649cc44d2c518820c2),(286,p 0x1931492641cc3cd24418820c2),(286,p 0x2d4a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step93843 : Forces 13 101 10 [3,1,0,0,0,7,0,5,0,9,2,6] [] Required := by
  refine priced 9999 [(833,p 0x192d282641cc3cd24418820c2),(1667,p 0x1325282239cc34b1c318818c2),(833,p 0x162108)] ?_
  decide +kernel

theorem step45764 : Forces 13 101 9 [3,1,0,0,0,7,0,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step93837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93838⟩, step93839⟩, step93840⟩, True.intro⟩, step93841⟩, True.intro⟩, step93842⟩, step93843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20182 : Forces 13 101 8 [3,1,0,0,0,7,0,5,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step45764
  decide +kernel

theorem step20183 : Forces 13 101 8 [3,1,0,0,0,0,7,5,0,0,2,6] [] Required := by
  refine priced 73 [(2,p 0x659312816939345134618828c2),(3,p 0x659312816939344f2c518828c2),(1,p 0x653252812939134b24418818c2),(2,p 0x32992941134b24418818c2),(1,p 0x32992941134b1c318818c2),(1,p 0x32992940f34b1c318818c2),(1,p 0x32992940f3491c318818c2)] ?_
  decide +kernel

theorem step20184 : Forces 13 101 8 [3,1,0,0,0,0,0,5,7,0,2,6] [] Required := by
  refine priced 10000 [(508,p 0x64c52462904d344f2c518828c2),(452,p 0x64c52462904d344d2c518828c2),(57,p 0x64c5245a904d344b24418820c2),(113,p 0x64b52452904d33c924418820c2),(113,p 0x5a944d13491c318818c2)] ?_
  decide +kernel

theorem step20185 : Forces 13 101 8 [3,1,0,0,0,0,0,5,0,7,2,6] [] Required := by
  refine priced 9999 [(588,p 0x3262504d13cd2c518820c2),(294,p 0x325a504d13cd24418820c2),(1177,p 0x264a5044f34b1c318818c2),(588,p 0x226962108),(588,p 0x63182108)] ?_
  decide +kernel

theorem step9111 : Forces 13 101 7 [3,1,0,0,0,0,0,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step20178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20179⟩, step20180⟩, step20181⟩, step20182⟩, step20183⟩, True.intro⟩, step20184⟩, step20185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3434 : Forces 13 101 6 [3,1,0,0,0,0,0,5,0,0,2,0] [] Required := by
  refine splitGap ?_ step9103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9104⟩, step9105⟩, step9106⟩, step9107⟩, step9108⟩, True.intro⟩, step9109⟩, step9110⟩, True.intro⟩, step9111⟩
  decide +kernel

theorem step3435 : Forces 13 101 6 [3,1,0,0,0,0,0,0,5,0,2,0] [] Required := by
  refine priced 10000 [(317,p 0x64c62cc98a4995d34cf34618828c2),(316,p 0x64c62cc98a4974d344d2c518828c2),(453,p 0x64c62cc98a4934d13cd24418820c2),(90,p 0x64c62cc98a4934d13cb24418818c2),(46,p 0x64c62cc98a49344f3cb24418818c2),(90,p 0x64c62cc96a4933cf3491c318818c2),(45,p 0x64c62c79a294a)] ?_
  decide +kernel

theorem step3436 : Forces 13 101 6 [3,1,0,0,0,0,0,0,0,5,2,0] [] Required := by
  refine priced 10000 [(357,p 0x64c62c63146574d13cd2c518820c2),(357,p 0x64c62c63146574d13cd24418820c2),(119,p 0x64c62c63145d344f34b24418820c2),(357,p 0x64c62c63145d344f34b24318818c2),(239,p 0x64c62c63145d344f34b1c318818c2),(357,p 0x64c62c63145d144f34b1c318818c2),(357,p 0x64c62c63144d144f34b1c318818c2),(1428,p 0x64c62c89e6962108)] ?_
  decide +kernel

theorem step9112 : Forces 13 101 7 [3,1,0,0,0,0,0,0,0,0,2,5] [6] Required := by
  refine priced 18 [(1,p 0x196594d344f2c518828c2),(1,p 0x196534d13cd24418820c2),(1,p 0x194d344f34b1c318818c2)] ?_
  decide +kernel

theorem step9113 : Forces 13 101 7 [3,1,6,0,0,0,0,0,0,0,2,5] [] Required := by
  refine collision 1 3 10 12 7 ?_
  decide +kernel

theorem step45765 : Forces 13 101 9 [3,1,0,6,0,0,0,0,0,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step45766 : Forces 13 101 9 [3,1,8,6,0,0,0,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x6596534d11ca40a51852882942),(1,p 0xcb29a689e3148),(1,p 0xca69a279a2948)] ?_
  decide +kernel

theorem step45767 : Forces 13 101 9 [3,1,0,6,8,0,0,0,0,0,2,5] [] Required := by
  refine priced 10001 [(556,p 0x6596534c831439882c518828c2),(555,p 0x65955344831439882c518828c2),(556,p 0xba689e318c)] ?_
  decide +kernel

end Pure13L101
