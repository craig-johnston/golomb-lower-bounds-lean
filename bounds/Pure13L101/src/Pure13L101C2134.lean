import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3885 : Forces 13 101 6 [2,4,0,0,0,1,0,0,0,0,3,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca649cc44f2c518828c2),(1,p 0x64c62ccb29a641cc3cd24418820c2),(1,p 0x64c62cca69a239cc34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step3886 : Forces 13 101 6 [2,4,5,0,0,1,0,0,0,0,3,0] [] Required := by
  refine priced 10003 [(556,p 0x32631665965324e62268c41852082902),(555,p 0x3263166594d320e61e58a41842082102),(556,p 0xc98c5994d34473987922106),(3333,p 0x6318)] ?_
  decide +kernel

theorem step3887 : Forces 13 101 6 [2,4,0,5,0,1,0,0,0,0,3,0] [] Required := by
  refine priced 10002 [(471,p 0x32631665965724e622414834518828c2),(117,p 0x3263166595d320e61e39482c518820c2),(118,p 0x3263166594d320e61e39482c418820c2),(118,p 0x3263166594d320e61e314824418820c2),(117,p 0x3263166594d120e61e314824418820c2),(353,p 0x3263166574d120e61a314824418820c2),(1177,p 0x326316),(2353,p 0x6318)] ?_
  decide +kernel

theorem step3888 : Forces 13 101 6 [2,4,0,0,5,1,0,0,0,0,3,0] [] Required := by
  refine collision 0 2 4 6 6 ?_
  decide +kernel

theorem step3889 : Forces 13 101 6 [2,4,0,0,0,1,5,0,0,0,3,0] [] Required := by
  refine collision 0 2 5 7 6 ?_
  decide +kernel

theorem step3890 : Forces 13 101 6 [2,4,0,0,0,1,0,5,0,0,3,0] [] Required := by
  refine priced 10002 [(139,p 0x32631665931282e51cc4d134618830c2),(278,p 0x32631665931282a49cc44f34618830c2),(139,p 0x3263166592d282649cc44d24418820c2),(138,p 0x32631665729282641cc44d24418820c2),(417,p 0x32631665729282241cc3cd24418820c2),(278,p 0x32631665525282241cc3491c318818c2),(1667,p 0x6318)] ?_
  decide +kernel

theorem step3891 : Forces 13 101 6 [2,4,0,0,0,1,0,0,5,0,3,0] [] Required := by
  refine priced 10000 [(158,p 0x32631664c524cae59cc4cf34618830c2),(340,p 0x32631664c524ca649cc4cd34518828c2),(746,p 0x32631664c5249a641cc3cd24418820c2),(68,p 0x32631664c52499e39cc3c91c318818c2),(23,p 0x19318b2278e730629418c6),(4208,p 0x6318)] ?_
  decide +kernel

theorem step3892 : Forces 13 101 6 [2,4,0,0,0,1,0,0,0,5,3,0] [] Required := by
  refine priced 9997 [(45,p 0x326316318a32cae59cc4d13c618830c2),(128,p 0x326316318a32cae59cc45134618830c2),(45,p 0x326316318a32caa51cc44f34618830c2),(21,p 0x326316318a32ca241cc44f34418820c2),(12,p 0x326316318a32ca241cc44d24418820c2),(145,p 0x326316318a32ca241cc3cd24418820c2),(160,p 0x326316318a32aa241cc3cd24418820c2),(602,p 0x326316318a2eaa241cc3cd24418820c2),(21,p 0x326316318a2eaa241cc3cd24318818c2),(157,p 0x326316318a2eaa241cc3cd1c318818c2),(20,p 0x326316318a2e9a241cc3cd1c318818c2),(140,p 0x326316318a2e8a241cc3cd1c318818c2),(66,p 0x326316318a268a241cc3491c318818c2),(140,p 0x326316318a2689e39cc3491c318818c2),(3298,p 0x6318)] ?_
  decide +kernel

theorem step21311 : Forces 13 101 8 [2,4,0,0,0,1,0,0,0,0,3,5] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step21312 : Forces 13 101 8 [2,4,7,0,0,1,0,0,0,0,3,5] [] Required := by
  refine priced 10002 [(313,p 0x65965324e62268c41862083102),(624,p 0x6594d320e61e68841842082102),(313,p 0x6534d120e61a48841842082102),(1250,p 0x5d34cf1ce61a2108)] ?_
  decide +kernel

theorem step21313 : Forces 13 101 8 [2,4,0,7,0,1,0,0,0,0,3,5] [] Required := by
  refine priced 10002 [(714,p 0x65965324e622394834418820c2),(715,p 0x6574d120e61e314824418820c2)] ?_
  decide +kernel

theorem step21314 : Forces 13 101 8 [2,4,0,0,7,1,0,0,0,0,3,5] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step21315 : Forces 13 101 8 [2,4,0,0,0,1,7,0,0,0,3,5] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step99226 : Forces 13 101 10 [2,4,0,0,0,1,0,7,0,0,3,5] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165249 : Forces 13 101 11 [2,4,9,0,0,1,0,7,0,0,3,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step165250 : Forces 13 101 11 [2,4,9,10,0,1,0,7,0,0,3,5] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step165251 : Forces 13 101 11 [2,4,9,0,10,1,0,7,0,0,3,5] [] Required := by
  refine priced 10004 [(725,p 0x1964c4a0992730839468c41862083102),(434,p 0x194c94a089073073942108),(435,p 0xca64a503c73982108),(435,p 0xba64a503c73982108),(145,p 0x25291e39cc)] ?_
  decide +kernel

theorem step165252 : Forces 13 101 11 [2,4,9,0,0,1,10,7,0,0,3,5] [] Required := by
  refine priced 10 [(1,p 0xcb24a5025271e68841842082102),(1,p 0x194c94a06962106),(1,p 0x55325281a2108)] ?_
  decide +kernel

theorem step165253 : Forces 13 101 11 [2,4,9,0,0,1,0,7,10,0,3,5] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e62268c41842082102)] ?_
  decide +kernel

theorem step165254 : Forces 13 101 11 [2,4,9,0,0,1,0,7,0,10,3,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step99227 : Forces 13 101 10 [2,4,9,0,0,1,0,7,0,0,3,5] [] Required := by
  refine splitGap ?_ step165249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165250⟩, step165251⟩, True.intro⟩, step165252⟩, True.intro⟩, step165253⟩, step165254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165255 : Forces 13 101 11 [2,4,0,9,0,1,0,7,0,0,3,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165256 : Forces 13 101 11 [2,4,10,9,0,1,0,7,0,0,3,5] [] Required := by
  refine priced 10001 [(769,p 0x32b92941120e61e3148),(769,p 0x32b92941120e61a3148),(770,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step165257 : Forces 13 101 11 [2,4,0,9,10,1,0,7,0,0,3,5] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0b92730839441c834618828c2),(454,p 0x1964c4a0992730839441c834618828c2)] ?_
  decide +kernel

theorem step165258 : Forces 13 101 11 [2,4,0,9,0,1,10,7,0,0,3,5] [] Required := by
  refine priced 10000 [(937,p 0x1964b4a04a4e252622394824418820c2),(625,p 0x65325281e314824418820c2),(157,p 0x174c94a0314a24318818c2),(312,p 0x5294)] ?_
  decide +kernel

theorem step165259 : Forces 13 101 11 [2,4,0,9,0,1,0,7,10,0,3,5] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e622394834618820c2),(1,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step252489 : Forces 13 101 12 [2,4,0,9,0,1,0,7,0,10,3,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252490 : Forces 13 101 12 [2,4,11,9,0,1,0,7,0,10,3,5] [] Required := by
  refine priced 9997 [(45,p 0x64c4a0b96731320a40e51862883142),(128,p 0x64c4a0b96731120a40c51862883142),(45,p 0x64c4a0a9473111ca40c51862883142),(21,p 0x1931282241cc4472903146),(12,p 0xc98941120e6223148),(145,p 0xc98941120e61e3148),(160,p 0xc94941120e61e3148),(780,p 0xb94941120e61e3148),(20,p 0xb92941120e61e3148),(140,p 0x16949120e61e3148),(66,p 0x4a52448398314a),(140,p 0x4a523c7398314a)] ?_
  decide +kernel

theorem step252491 : Forces 13 101 12 [2,4,0,9,11,1,0,7,0,10,3,5] [] Required := by
  refine priced 9999 [(278,p 0x64c4a0b96730939441c834618830c2),(416,p 0x64c4a0992730839439c834618830c2),(417,p 0x2e4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step252492 : Forces 13 101 12 [2,4,0,9,0,1,11,7,0,10,3,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step252493 : Forces 13 101 12 [2,4,0,9,0,1,0,7,11,10,3,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step165260 : Forces 13 101 11 [2,4,0,9,0,1,0,7,0,10,3,5] [] Required := by
  refine splitGap ?_ step252489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252490⟩, True.intro⟩, step252491⟩, True.intro⟩, step252492⟩, True.intro⟩, step252493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99228 : Forces 13 101 10 [2,4,0,9,0,1,0,7,0,0,3,5] [] Required := by
  refine splitGap ?_ step165255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165256⟩, True.intro⟩, step165257⟩, True.intro⟩, step165258⟩, True.intro⟩, step165259⟩, step165260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252494 : Forces 13 101 12 [2,4,0,0,9,1,0,7,0,0,3,5] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step252495 : Forces 13 101 12 [2,4,11,0,9,1,0,7,0,0,3,5] [] Required := by
  refine priced 10004 [(667,p 0x1964c4a0992730939478c41862083102),(1333,p 0xca64a503c73982108)] ?_
  decide +kernel

theorem step252496 : Forces 13 101 12 [2,4,0,11,9,1,0,7,0,0,3,5] [] Required := by
  refine priced 10002 [(667,p 0x1964c4a0992730839441c834618830c2),(666,p 0xcae4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step252497 : Forces 13 101 12 [2,4,0,0,9,1,11,7,0,0,3,5] [] Required := by
  refine priced 10005 [(455,p 0x1964c4a0624e292612929134618828c2),(454,p 0x653252812938b24418818c2),(909,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step252498 : Forces 13 101 12 [2,4,0,0,9,1,0,7,11,0,3,5] [] Required := by
  refine priced 9998 [(301,p 0x19314918a4172ce612729134618830c2),(75,p 0x19314918a41324e610728f34618830c2),(601,p 0x19314918a41324e610728d34418820c2)] ?_
  decide +kernel

theorem step252499 : Forces 13 101 12 [2,4,0,0,9,1,0,7,0,11,3,5] [] Required := by
  refine priced 10002 [(267,p 0xc98941324e610728f34618830c2),(333,p 0xc98941324e610728d34418820c2),(933,p 0xb92941120e60e728d24318818c2),(134,p 0x4c94a078e73091c318818c2)] ?_
  decide +kernel

theorem step165261 : Forces 13 101 11 [2,4,0,0,9,1,0,7,0,0,3,5] [] Required := by
  refine splitGap ?_ step252494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252495⟩, step252496⟩, True.intro⟩, True.intro⟩, step252497⟩, True.intro⟩, step252498⟩, step252499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99229 : Forces 13 101 10 [2,4,0,0,9,1,0,7,0,0,3,5] [] Required := by
  refine advance 4 6 ?_ step165261
  decide +kernel

theorem step99230 : Forces 13 101 10 [2,4,0,0,0,1,9,7,0,0,3,5] [] Required := by
  refine priced 10000 [(323,p 0x32c92940949c4a4c44d24418820c2),(645,p 0x32b92940949c4a4c44d24418820c2),(322,p 0x195c94a04a4e3cd24418820c2),(323,p 0xcaa4a5034b1c318818c2),(322,p 0xca64a5034b1c318818c2),(323,p 0x194c94a069218c6)] ?_
  decide +kernel

theorem step99231 : Forces 13 101 10 [2,4,0,0,0,1,0,7,9,0,3,5] [] Required := by
  refine priced 25 [(1,p 0x32629231482649cc44f34618830c2),(2,p 0x3262922d482649cc44d24418820c2)] ?_
  decide +kernel

theorem step99232 : Forces 13 101 10 [2,4,0,0,0,1,0,7,0,9,3,5] [] Required := by
  refine priced 10 [(1,p 0x1929282241cc3cd24418820c2),(1,p 0x1725282241cc3cd24318818c2)] ?_
  decide +kernel

theorem step48644 : Forces 13 101 9 [2,4,0,0,0,1,0,7,0,0,3,5] [] Required := by
  refine splitGap ?_ step99226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99227⟩, step99228⟩, step99229⟩, True.intro⟩, step99230⟩, True.intro⟩, step99231⟩, step99232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21316 : Forces 13 101 8 [2,4,0,0,0,1,0,7,0,0,3,5] [] Required := by
  refine advance 10 12 ?_ step48644
  decide +kernel

theorem step99233 : Forces 13 101 10 [2,4,0,0,0,1,0,0,7,0,3,5] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99234 : Forces 13 101 10 [2,4,9,0,0,1,0,0,7,0,3,5] [] Required := by
  refine priced 10001 [(154,p 0x32629265324e62278c41862083102),(461,p 0x3262925d324e62268c41842082102),(616,p 0x3262924d320e61e68841842082102),(615,p 0x5a944cf1ce61a2108)] ?_
  decide +kernel

theorem step99235 : Forces 13 101 10 [2,4,0,9,0,1,0,0,7,0,3,5] [] Required := by
  refine priced 10001 [(54,p 0x32629265930e626414834618830c2),(484,p 0x32629265324e622394834618820c2),(107,p 0x32629265324e61e394824418820c2),(645,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step99236 : Forces 13 101 10 [2,4,0,0,9,1,0,0,7,0,3,5] [] Required := by
  refine priced 9999 [(214,p 0x3262926572ce612728f34618830c2),(357,p 0x32629265324e612728f34618830c2),(572,p 0x3262924d120e60e728d24318818c2),(286,p 0x2d4a2678e73091c318818c2)] ?_
  decide +kernel

theorem step99237 : Forces 13 101 10 [2,4,0,0,0,1,9,0,7,0,3,5] [] Required := by
  refine priced 10002 [(222,p 0x32629264941c4a0c4cf34618828c2),(445,p 0x3262924c941c4a0c3cd24418820c2),(222,p 0x3262924c941c4a0c3cd24418818c2),(667,p 0x3262924c941c420c3cd24418818c2),(222,p 0x21081a48e18c4)] ?_
  decide +kernel

theorem step99238 : Forces 13 101 10 [2,4,0,0,0,1,0,9,7,0,3,5] [] Required := by
  refine priced 25 [(1,p 0x32629231482649cc44f34618830c2),(2,p 0x3262922d482649cc44d24418820c2)] ?_
  decide +kernel

theorem step99239 : Forces 13 101 10 [2,4,0,0,0,1,0,0,7,9,3,5] [] Required := by
  refine priced 9997 [(45,p 0xcae59cc4d13c618830c2),(128,p 0xcae59cc45134618830c2),(45,p 0xcaa51cc44f34618830c2),(21,p 0xca241cc44f34418820c2),(12,p 0xca241cc44d24418820c2),(145,p 0xca241cc3cd24418820c2),(762,p 0xaa241cc3cd24418820c2),(21,p 0xaa241cc3cd24318818c2),(157,p 0xaa241cc3cd1c318818c2),(20,p 0x9a241cc3cd1c318818c2),(140,p 0x8a241cc3cd1c318818c2),(66,p 0x8a241cc3491c318818c2),(140,p 0x89e39cc3491c318818c2)] ?_
  decide +kernel

theorem step48645 : Forces 13 101 9 [2,4,0,0,0,1,0,0,7,0,3,5] [] Required := by
  refine splitGap ?_ step99233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99234⟩, step99235⟩, step99236⟩, True.intro⟩, step99237⟩, step99238⟩, True.intro⟩, step99239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21317 : Forces 13 101 8 [2,4,0,0,0,1,0,0,7,0,3,5] [] Required := by
  refine advance 10 12 ?_ step48645
  decide +kernel

theorem step21318 : Forces 13 101 8 [2,4,0,0,0,1,0,0,0,7,3,5] [] Required := by
  refine priced 10000 [(667,p 0x32ca241cc3cd24418820c2),(666,p 0x2e9a241cc34d24418820c2),(2000,p 0x4d13c739869218c6)] ?_
  decide +kernel

theorem step9860 : Forces 13 101 7 [2,4,0,0,0,1,0,0,0,0,3,5] [] Required := by
  refine splitGap ?_ step21311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21312⟩, step21313⟩, step21314⟩, True.intro⟩, step21315⟩, step21316⟩, step21317⟩, step21318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3893 : Forces 13 101 6 [2,4,0,0,0,1,0,0,0,0,3,5] [] Required := by
  refine advance 0 2 ?_ step9860
  decide +kernel

theorem step1333 : Forces 13 101 5 [2,4,0,0,0,1,0,0,0,0,3,0] [] Required := by
  refine splitGap ?_ step3885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3886⟩, step3887⟩, step3888⟩, True.intro⟩, step3889⟩, step3890⟩, step3891⟩, step3892⟩, True.intro⟩, step3893⟩
  decide +kernel

theorem step1334 : Forces 13 101 5 [2,0,4,0,0,1,0,0,0,0,3,0] [] Required := by
  refine priced 10 [(1,p 0x64c62ccb2ba649cc44d1883122082),(1,p 0x64c62cba689e39cc34910830e1882)] ?_
  decide +kernel

theorem step1335 : Forces 13 101 5 [2,0,0,4,0,1,0,0,0,0,3,0] [] Required := by
  refine priced 10001 [(381,p 0x64c62ccb2cae51cc44829069a3082),(286,p 0x64c62ccb2ba649cc3c72905922082),(190,p 0x64c62ccb29a241cc3c72904922082),(381,p 0x64c62ccae9a241cc3462904922082),(95,p 0x19318b14a5111ce70a1082),(429,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1336 : Forces 13 101 5 [2,0,0,0,4,1,0,0,0,0,3,0] [] Required := by
  refine priced 10002 [(586,p 0x64c62ccb2ca649cc24e51e69a3082),(34,p 0x64c62ccb2ba241cc20e51a48e1882),(368,p 0x64c62ccae9a241cc20e51a38e1882),(226,p 0x64c62ccae9a239cc1ce51638e1882),(118,p 0x64c62ccae99e39cc1ce51638e1882),(226,p 0x3263166534cf1ce61638e1882),(17,p 0x3263165d344739c38a1082),(92,p 0x64c62c5a9421080a1082),(16,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step1337 : Forces 13 101 5 [2,0,0,0,0,1,4,0,0,0,3,0] [] Required := by
  refine priced 10002 [(247,p 0x64c62ccb2c98838c4189a279e3882),(103,p 0x64c62ccb2992838841879e4922082),(761,p 0x64c62ccb2992838841879a4922082),(103,p 0x64c62ccaa990838841879a38e1882),(21,p 0x64c62ccaa990838841879238e1882),(61,p 0x64c62ccaa890838841879238e1882),(124,p 0x64c62cba6890838841879238e1882),(123,p 0x19318b14a50842038a1082),(62,p 0xc98c58842038a1082),(123,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step1338 : Forces 13 101 5 [2,0,0,0,0,1,0,4,0,0,3,0] [] Required := by
  refine priced 10000 [(345,p 0x64c62ccb2625054a3988a269a3082),(345,p 0x64c62ccb262504c939889a6922082),(344,p 0x64c62ccae525044839879a4922082),(345,p 0x64c62cca64a5044839869238e1882),(1035,p 0xc6301084),(345,p 0x6318)] ?_
  decide +kernel

theorem step1339 : Forces 13 101 5 [2,0,0,0,0,1,0,0,4,0,3,0] [] Required := by
  refine priced 10001 [(217,p 0x64c62cc98a49954a39899e79a3082),(218,p 0x64c62cc98a49954939899e69a3082),(435,p 0x64c62cc98a4954c939879a4922082),(217,p 0x64c62cc98a4934c839879a4922082),(217,p 0x64c62cc96a4933c739869238e1882),(435,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1340 : Forces 13 101 5 [2,0,0,0,0,1,0,0,0,4,3,0] [] Required := by
  refine priced 10 [(1,p 0x64c62c63145d544839879a4922082),(1,p 0x64c62c63145d544839879a48e1882)] ?_
  decide +kernel

end Pure13L101
