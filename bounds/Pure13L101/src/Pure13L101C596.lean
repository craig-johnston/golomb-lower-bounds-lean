import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29871 : Forces 13 101 9 [1,0,0,0,3,0,7,0,5,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step117317 : Forces 13 101 11 [1,8,0,0,3,0,7,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step187109 : Forces 13 101 12 [1,8,10,0,3,0,7,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187110 : Forces 13 101 12 [1,8,10,11,3,0,7,0,5,0,2,4] [] Required := by
  refine priced 25 [(1,p 0x32629264b41c99262873103186),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step187111 : Forces 13 101 12 [1,8,10,0,3,11,7,0,5,0,2,4] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step187112 : Forces 13 101 12 [1,8,10,0,3,0,7,11,5,0,2,4] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step187113 : Forces 13 101 12 [1,8,10,0,3,0,7,0,5,11,2,4] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step117318 : Forces 13 101 11 [1,8,10,0,3,0,7,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187110⟩, True.intro⟩, step187111⟩, True.intro⟩, step187112⟩, True.intro⟩, step187113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117319 : Forces 13 101 11 [1,8,0,10,3,0,7,0,5,0,2,4] [] Required := by
  refine priced 10000 [(128,p 0x19314932620e4c931441883c618830c2),(342,p 0x193149325a0e4c9314398834518828c2),(299,p 0x1931492e4a0e447314398834518828c2),(385,p 0x193149264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step187114 : Forces 13 101 12 [1,8,0,0,3,10,7,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step187115 : Forces 13 101 12 [1,8,11,0,3,10,7,0,5,0,2,4] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step187116 : Forces 13 101 12 [1,8,0,11,3,10,7,0,5,0,2,4] [] Required := by
  refine priced 10001 [(727,p 0x64c524c9283894184a0a34518828c2),(91,p 0x3262925c941c420c34518828c2),(455,p 0x19314926420e24318818c2)] ?_
  decide +kernel

theorem step187117 : Forces 13 101 12 [1,8,0,0,3,10,7,11,5,0,2,4] [] Required := by
  refine priced 10001 [(741,p 0x19314918a40f34518828c2),(370,p 0x19314918a40d2c318818c2)] ?_
  decide +kernel

theorem step187118 : Forces 13 101 12 [1,8,0,0,3,10,7,0,5,11,2,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step117320 : Forces 13 101 11 [1,8,0,0,3,10,7,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187115⟩, step187116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187117⟩, True.intro⟩, step187118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117321 : Forces 13 101 11 [1,8,0,0,3,0,7,10,5,0,2,4] [] Required := by
  refine priced 33 [(2,p 0x19314918a40c51c992628f34518828c2),(1,p 0xc98a48c520992628f34518828c2)] ?_
  decide +kernel

theorem step117322 : Forces 13 101 11 [1,8,0,0,3,0,7,0,5,10,2,4] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step63528 : Forces 13 101 10 [1,8,0,0,3,0,7,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step117317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117318⟩, step117319⟩, True.intro⟩, step117320⟩, True.intro⟩, step117321⟩, True.intro⟩, step117322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29872 : Forces 13 101 9 [1,8,0,0,3,0,7,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63528
  decide +kernel

theorem step63529 : Forces 13 101 10 [1,0,8,0,3,0,7,0,5,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step187119 : Forces 13 101 12 [1,9,8,0,3,0,7,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187120 : Forces 13 101 12 [1,9,8,11,3,0,7,0,5,0,2,4] [] Required := by
  refine priced 25 [(1,p 0x32629264b41c99262873103186),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step187121 : Forces 13 101 12 [1,9,8,0,3,11,7,0,5,0,2,4] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step187122 : Forces 13 101 12 [1,9,8,0,3,0,7,11,5,0,2,4] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step187123 : Forces 13 101 12 [1,9,8,0,3,0,7,0,5,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117323 : Forces 13 101 11 [1,9,8,0,3,0,7,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step187119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187120⟩, True.intro⟩, step187121⟩, True.intro⟩, step187122⟩, True.intro⟩, step187123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63530 : Forces 13 101 10 [1,9,8,0,3,0,7,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117323
  decide +kernel

theorem step63531 : Forces 13 101 10 [1,0,8,9,3,0,7,0,5,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step63532 : Forces 13 101 10 [1,0,8,0,3,9,7,0,5,0,2,4] [] Required := by
  refine priced 51 [(1,p 0x193149325a0e250612828f1c831a3082),(2,p 0x193149325a0e250612828f1883162882),(3,p 0x64c524992838d14830e1882)] ?_
  decide +kernel

theorem step63533 : Forces 13 101 10 [1,0,8,0,3,0,7,9,5,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63534 : Forces 13 101 10 [1,0,8,0,3,0,7,0,5,9,2,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step29873 : Forces 13 101 9 [1,0,8,0,3,0,7,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step63529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63530⟩, True.intro⟩, step63531⟩, True.intro⟩, step63532⟩, True.intro⟩, step63533⟩, True.intro⟩, step63534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29874 : Forces 13 101 9 [1,0,0,8,3,0,7,0,5,0,2,4] [] Required := by
  refine priced 10001 [(725,p 0x32629264a41c99062873106962882),(145,p 0x32629254941c88e62873105962882),(289,p 0x3262924c941c78e628731058e1882)] ?_
  decide +kernel

theorem step29875 : Forces 13 101 9 [1,0,0,0,3,8,7,0,5,0,2,4] [] Required := by
  refine priced 16 [(1,p 0x32629264a41c4a0c25051e7962882),(1,p 0xc98a49325071a48e1882),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step29876 : Forces 13 101 9 [1,0,0,0,3,0,7,8,5,0,2,4] [] Required := by
  refine priced 9997 [(476,p 0x326292314818a39324c51e6962882),(476,p 0x19314918a41320c51e5962882),(238,p 0x34631438a1082),(715,p 0x38a1082)] ?_
  decide +kernel

theorem step29877 : Forces 13 101 9 [1,0,0,0,3,0,7,0,5,8,2,4] [] Required := by
  refine priced 10002 [(75,p 0xc94839320c51e6962882),(298,p 0xc94839320c51e5962882),(75,p 0xc92839320c51e5962882),(74,p 0xc92839120c51e5962882),(299,p 0xc92839120c51a5962882),(75,p 0xa90839120c51a5961882),(149,p 0x990838f1cc51a38e1882),(373,p 0x890838f1cc51638e1882),(149,p 0x10840f18c51638e1882),(75,p 0xa1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step13734 : Forces 13 101 8 [1,0,0,0,3,0,7,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step29871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29872⟩, step29873⟩, step29874⟩, True.intro⟩, step29875⟩, True.intro⟩, step29876⟩, True.intro⟩, step29877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13735 : Forces 13 101 8 [1,0,0,0,3,0,0,7,5,0,2,4] [] Required := by
  refine priced 40 [(1,p 0x64c524629065524c51e6962882),(2,p 0x64c52462904d324c51a6962882),(1,p 0x64c52462904d320c51a5962882)] ?_
  decide +kernel

theorem step13736 : Forces 13 101 8 [1,0,0,0,3,0,0,0,5,7,2,4] [] Required := by
  refine priced 18 [(1,p 0x194d320c51e5962882),(1,p 0x134d11cc51a4922082),(1,p 0x1344f18c51638e1882)] ?_
  decide +kernel

theorem step2613 : Forces 13 101 6 [1,0,0,0,3,0,0,0,0,5,2,4] [] Required := by
  refine priced 10000 [(588,p 0x6595d120c51e6962882),(294,p 0x65544f1cc51a58e1882),(589,p 0x55144f18c51638e1882),(294,p 0x55144d18c51638a1082),(294,p 0x113cd18c51238a1082),(294,p 0x113c631838a1082)] ?_
  decide +kernel

theorem step858 : Forces 13 101 5 [1,0,0,0,0,3,0,0,0,0,2,0] [4] Required := by
  refine priced 18 [(1,p 0xc98c5996594c939889e5962882),(1,p 0xc98c5996534c839879a4922082),(1,p 0xc98c5994d344739869638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step6537 : Forces 13 101 7 [1,4,0,0,0,3,0,0,0,0,2,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca649cc44f2c518828c2),(1,p 0x64c62ccb29a641cc3cd24418820c2),(1,p 0x64c62cca69a239cc34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step6538 : Forces 13 101 7 [1,4,6,0,0,3,0,0,0,0,2,0] [] Required := by
  refine priced 9999 [(116,p 0x32631665965324e62678e41862083102),(233,p 0x3263166595d324e62678e41862083102),(116,p 0x3263166595d324e62268c41862083102),(930,p 0x3263166574d120e61a48841842082102),(1512,p 0x32631655344739c294a),(116,p 0x19318b264210)] ?_
  decide +kernel

theorem step6539 : Forces 13 101 7 [1,4,0,6,0,3,0,0,0,0,2,0] [] Required := by
  refine priced 10000 [(217,p 0x32631665965724e622414834618830c2),(218,p 0x32631665965724e622414834518828c2),(217,p 0x3263166595d320e61e314824418820c2),(218,p 0x3263166594d320e61e314824418820c2),(434,p 0x3263166574d120e61e314824418820c2)] ?_
  decide +kernel

theorem step6540 : Forces 13 101 7 [1,4,0,0,6,3,0,0,0,0,2,0] [] Required := by
  refine priced 10000 [(357,p 0x32631665965724e612728f34618830c2),(238,p 0x32631665965324e610728f34618830c2),(595,p 0x3263166574d120e60e728d1c318818c2),(120,p 0x19318b32aa688e730b1c318818c2),(238,p 0x64c62cba688e73891c318818c2)] ?_
  decide +kernel

theorem step6541 : Forces 13 101 7 [1,4,0,0,0,3,6,0,0,0,2,0] [] Required := by
  refine priced 10000 [(196,p 0x32631665964c41c620c4d13c718838c2),(980,p 0x3263166594c941c420c3cd24418820c2),(393,p 0x3263166534c841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step13737 : Forces 13 101 8 [1,4,0,0,0,3,0,6,0,0,2,0] [7] Required := by
  refine priced 18 [(1,p 0x32631665931282649cc44f2c518828c2),(1,p 0x32631665925282641cc3cd24418820c2),(1,p 0x32631665325282239cc34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step13738 : Forces 13 101 8 [1,4,7,0,0,3,0,6,0,0,2,0] [] Required := by
  refine priced 10002 [(411,p 0x19318b32c98941524e62268c41852082902),(222,p 0x19318b32c98941324e62268c41852082902),(126,p 0x19318b32c96941320e62268a41852082902),(159,p 0x19318b32b94941320e62258a41852082902),(601,p 0x64c62cca64a504483986922106),(32,p 0x19318b32992940839c5922106),(31,p 0x64c62ca92948839c294a),(665,p 0x6318)] ?_
  decide +kernel

theorem step13739 : Forces 13 101 8 [1,4,0,7,0,3,0,6,0,0,2,0] [] Required := by
  refine priced 10002 [(471,p 0x19318b32c98941724e622414834518828c2),(117,p 0x19318b32c96941320e61e39482c518820c2),(118,p 0x19318b32c92941320e61e39482c418820c2),(118,p 0x19318b32c92941320e61e314824418820c2),(117,p 0x19318b32c92941120e61e314824418820c2),(353,p 0x19318b32b92941120e61a314824418820c2),(1177,p 0x326316),(2353,p 0x6318)] ?_
  decide +kernel

theorem step13740 : Forces 13 101 8 [1,4,0,0,7,3,0,6,0,0,2,0] [] Required := by
  refine priced 10000 [(833,p 0x19318b32c98941324e610728f2c518828c2),(834,p 0xc98c5994c94a088e730b1c318818c2),(3333,p 0x6318)] ?_
  decide +kernel

theorem step13741 : Forces 13 101 8 [1,4,0,0,0,3,7,6,0,0,2,0] [] Required := by
  refine priced 18 [(1,p 0x19318b32c98940949c4a4c44f2c518828c2),(1,p 0xc98c5996494a04a4e3cd24418820c2),(1,p 0x64c62cca64a5034b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step13742 : Forces 13 101 8 [1,4,0,0,0,3,0,6,7,0,2,0] [] Required := by
  refine priced 10001 [(857,p 0x19318b32629231482649cc44f2c518828c2),(286,p 0x19318b3262922d482649cc44b24418820c2)] ?_
  decide +kernel

theorem step13743 : Forces 13 101 8 [1,4,0,0,0,3,0,6,0,7,2,0] [] Required := by
  refine priced 9999 [(392,p 0x19318b18c51931282e51cc45134618830c2),(588,p 0x19318b18c5172d282241cc3cd24418820c2),(196,p 0x19318b18c51725282241cc34b1c318818c2),(197,p 0x19318b18c51325282239cc34b1c318818c2),(196,p 0x64c62c631425292239cc3491c318818c2)] ?_
  decide +kernel

theorem step29878 : Forces 13 101 9 [1,4,0,0,0,3,0,6,0,0,2,7] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step29879 : Forces 13 101 9 [1,4,8,0,0,3,0,6,0,0,2,7] [] Required := by
  refine priced 9999 [(376,p 0x32c98941324e62268c41862083102),(108,p 0x32c96941120e61a68841842082102),(484,p 0x32b92941120e61a68841842082102),(107,p 0x32b92941120e61a58841842082102),(1398,p 0x2e99294111ce61a2108)] ?_
  decide +kernel

theorem step29880 : Forces 13 101 9 [1,4,0,8,0,3,0,6,0,0,2,7] [] Required := by
  refine priced 10001 [(474,p 0x32c9894172ce622414834618830c2),(52,p 0x32c98941324e622394834518828c2),(106,p 0x32c96941320e61e314824418820c2),(52,p 0x32c96941120e61e314824418820c2),(105,p 0x32c92941120e61e314824418820c2),(369,p 0x32a92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step29881 : Forces 13 101 9 [1,4,0,0,8,3,0,6,0,0,2,7] [] Required := by
  refine priced 10001 [(317,p 0x32c98941324e610728f34618830c2),(477,p 0x32c96941324e610728d2c418820c2),(476,p 0x32b92941120e60e728d24318818c2),(317,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step29882 : Forces 13 101 9 [1,4,0,0,0,3,8,6,0,0,2,7] [] Required := by
  refine priced 9999 [(370,p 0x32c96940949c4a4c44d24418820c2),(741,p 0x32b92940949c4a4c44d24418820c2),(1111,p 0xca64a5034b1c318818c2),(1111,p 0x2108)] ?_
  decide +kernel

theorem step29883 : Forces 13 101 9 [1,4,0,0,0,3,0,6,8,0,2,7] [] Required := by
  refine priced 10002 [(154,p 0x32629231482a49cc4cf34618830c2),(461,p 0x32629231482649cc44d34518828c2),(539,p 0x3262922d482649cc44d24418820c2),(308,p 0x739c18c6)] ?_
  decide +kernel

theorem step29884 : Forces 13 101 9 [1,4,0,0,0,3,0,6,0,8,2,7] [] Required := by
  refine priced 10000 [(667,p 0x192d282641cc44d24418820c2),(333,p 0x192d282241cc3cd24418820c2),(333,p 0x1729282241cc3cd24418820c2),(667,p 0x25292239cc3491c318818c2),(1333,p 0x162108)] ?_
  decide +kernel

theorem step13744 : Forces 13 101 8 [1,4,0,0,0,3,0,6,0,0,2,7] [] Required := by
  refine splitGap ?_ step29878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29879⟩, step29880⟩, step29881⟩, True.intro⟩, step29882⟩, True.intro⟩, step29883⟩, step29884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6542 : Forces 13 101 7 [1,4,0,0,0,3,0,6,0,0,2,0] [] Required := by
  refine splitGap ?_ step13737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13738⟩, step13739⟩, step13740⟩, True.intro⟩, step13741⟩, True.intro⟩, step13742⟩, step13743⟩, True.intro⟩, step13744⟩
  decide +kernel

theorem step6543 : Forces 13 101 7 [1,4,0,0,0,3,0,0,6,0,2,0] [] Required := by
  refine priced 10002 [(303,p 0x32631664c524caa49cc4cf34618830c2),(341,p 0x32631664c524ba649cc44d2c418820c2),(568,p 0x32631664c5249a641cc3cd24418820c2),(76,p 0x32631664b5249a239cc3cb1c318818c2),(76,p 0x32631664b52499e39cc3491c318818c2),(38,p 0xc98c58b52899e39cc3491c318818c2)] ?_
  decide +kernel

theorem step6544 : Forces 13 101 7 [1,4,0,0,0,3,0,0,0,6,2,0] [] Required := by
  refine priced 10000 [(1333,p 0x326316318a32aa241cc3cd24418820c2),(667,p 0x326316318a269a239cc34b1c318818c2),(667,p 0x19318b18c51344f1ce61a2108)] ?_
  decide +kernel

theorem step13745 : Forces 13 101 8 [1,4,0,0,0,3,0,0,0,0,2,6] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step13746 : Forces 13 101 8 [1,4,7,0,0,3,0,0,0,0,2,6] [] Required := by
  refine priced 2 [(1,p 0x174d33c73986922106)] ?_
  decide +kernel

theorem step63535 : Forces 13 101 10 [1,4,0,7,0,3,0,0,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step63536 : Forces 13 101 10 [1,4,9,7,0,3,0,0,0,0,2,6] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step63537 : Forces 13 101 10 [1,4,0,7,9,3,0,0,0,0,2,6] [] Required := by
  refine priced 40 [(3,p 0x32cb2992730839441c834618830c2),(1,p 0x195d344739839ca24318818c2),(3,p 0xba689e39cc),(1,p 0xba64210)] ?_
  decide +kernel

theorem step63538 : Forces 13 101 10 [1,4,0,7,0,3,9,0,0,0,2,6] [] Required := by
  refine priced 10002 [(833,p 0x32caa4a0e250622394824418820c2),(834,p 0x32ba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step117324 : Forces 13 101 11 [1,4,0,7,0,3,0,9,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117325 : Forces 13 101 11 [1,4,10,7,0,3,0,9,0,0,2,6] [] Required := by
  refine priced 10000 [(588,p 0x1964c4a0992730f1ca40c51852882942),(588,p 0x32b92941320e61a3148),(589,p 0x32992941120e61a2948)] ?_
  decide +kernel

theorem step117326 : Forces 13 101 11 [1,4,0,7,10,3,0,9,0,0,2,6] [] Required := by
  refine priced 9997 [(208,p 0x1964c4a0b92730939441c834618830c2),(625,p 0x1964c4a0992730839441c834618830c2),(1042,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step187124 : Forces 13 101 12 [1,4,0,7,0,3,10,9,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step187125 : Forces 13 101 12 [1,4,11,7,0,3,10,9,0,0,2,6] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step187126 : Forces 13 101 12 [1,4,0,7,11,3,10,9,0,0,2,6] [] Required := by
  refine priced 9999 [(556,p 0x65931281493894984a4a34618830c2),(277,p 0x1964b4a04a4e34618830c2),(1111,p 0x2e4a52)] ?_
  decide +kernel

theorem step187127 : Forces 13 101 12 [1,4,0,7,0,3,10,9,11,0,2,6] [] Required := by
  refine priced 13 [(1,p 0x3262922d482239482c418820c2),(1,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step187128 : Forces 13 101 12 [1,4,0,7,0,3,10,9,0,11,2,6] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step117327 : Forces 13 101 11 [1,4,0,7,0,3,10,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step187124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187125⟩, True.intro⟩, step187126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187127⟩, step187128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187129 : Forces 13 101 12 [1,4,0,7,0,3,0,9,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187130 : Forces 13 101 12 [1,4,11,7,0,3,0,9,10,0,2,6] [] Required := by
  refine priced 5 [(1,p 0x192d492641cc3462902946)] ?_
  decide +kernel

theorem step187131 : Forces 13 101 12 [1,4,0,7,11,3,0,9,10,0,2,6] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520b92730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step187132 : Forces 13 101 12 [1,4,0,7,0,3,11,9,10,0,2,6] [] Required := by
  refine priced 13 [(1,p 0x3262922d482239482c418820c2),(1,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step187133 : Forces 13 101 12 [1,4,0,7,0,3,0,9,10,11,2,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step117328 : Forces 13 101 11 [1,4,0,7,0,3,0,9,10,0,2,6] [] Required := by
  refine splitGap ?_ step187129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187130⟩, True.intro⟩, step187131⟩, True.intro⟩, step187132⟩, True.intro⟩, True.intro⟩, step187133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187134 : Forces 13 101 12 [1,4,0,7,0,3,0,9,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187135 : Forces 13 101 12 [1,4,11,7,0,3,0,9,0,10,2,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step187136 : Forces 13 101 12 [1,4,0,7,11,3,0,9,0,10,2,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step361144 : Forces 13 101 14 [1,4,0,7,0,3,11,9,0,10,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361145 : Forces 13 101 14 [1,4,13,7,0,3,11,9,0,10,2,6] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step361146 : Forces 13 101 14 [1,4,0,7,13,3,11,9,0,10,2,6] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step361147 : Forces 13 101 14 [1,4,0,7,0,3,11,9,13,10,2,6] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step275335 : Forces 13 101 13 [1,4,0,7,0,3,11,9,0,10,2,6] [] Required := by
  refine splitGap ?_ step361144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361145⟩, True.intro⟩, step361146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187137 : Forces 13 101 12 [1,4,0,7,0,3,11,9,0,10,2,6] [] Required := by
  refine advance 9 11 ?_ step275335
  decide +kernel

theorem step187138 : Forces 13 101 12 [1,4,0,7,0,3,0,9,11,10,2,6] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step117329 : Forces 13 101 11 [1,4,0,7,0,3,0,9,0,10,2,6] [] Required := by
  refine splitGap ?_ step187134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187135⟩, True.intro⟩, step187136⟩, True.intro⟩, step187137⟩, True.intro⟩, step187138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63539 : Forces 13 101 10 [1,4,0,7,0,3,0,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step117324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117325⟩, True.intro⟩, step117326⟩, True.intro⟩, step117327⟩, True.intro⟩, step117328⟩, step117329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117330 : Forces 13 101 11 [1,4,0,7,0,3,0,0,9,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117331 : Forces 13 101 11 [1,4,10,7,0,3,0,0,9,0,2,6] [] Required := by
  refine priced 4998 [(156,p 0x1931492e992730f1ca40c51862883142),(625,p 0x3262924d320e61e3148)] ?_
  decide +kernel

theorem step117332 : Forces 13 101 11 [1,4,0,7,10,3,0,0,9,0,2,6] [] Required := by
  refine priced 10000 [(455,p 0x19314932992730839439c834618830c2),(454,p 0x19314932992730839439c834518828c2),(909,p 0xb52889e39cc)] ?_
  decide +kernel

theorem step117333 : Forces 13 101 11 [1,4,0,7,0,3,10,0,9,0,2,6] [] Required := by
  refine priced 10003 [(323,p 0x193149325a0e2d062641483c618830c2),(967,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step187139 : Forces 13 101 12 [1,4,0,7,0,3,0,10,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step187140 : Forces 13 101 12 [1,4,11,7,0,3,0,10,9,0,2,6] [] Required := by
  refine priced 5 [(1,p 0x192d492641cc3462902946)] ?_
  decide +kernel

theorem step187141 : Forces 13 101 12 [1,4,0,7,11,3,0,10,9,0,2,6] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520b92730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step187142 : Forces 13 101 12 [1,4,0,7,0,3,11,10,9,0,2,6] [] Required := by
  refine priced 13 [(1,p 0x3262922d482239482c418820c2),(1,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step187143 : Forces 13 101 12 [1,4,0,7,0,3,0,10,9,11,2,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step117334 : Forces 13 101 11 [1,4,0,7,0,3,0,10,9,0,2,6] [] Required := by
  refine splitGap ?_ step187139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187140⟩, True.intro⟩, step187141⟩, True.intro⟩, step187142⟩, True.intro⟩, True.intro⟩, step187143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117335 : Forces 13 101 11 [1,4,0,7,0,3,0,0,9,10,2,6] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e314824418820c2),(834,p 0x4d11ce61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step63540 : Forces 13 101 10 [1,4,0,7,0,3,0,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step117330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117331⟩, True.intro⟩, step117332⟩, True.intro⟩, step117333⟩, step117334⟩, True.intro⟩, step117335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63541 : Forces 13 101 10 [1,4,0,7,0,3,0,0,0,9,2,6] [] Required := by
  refine priced 10002 [(1667,p 0x194d120e61e314824418820c2),(1666,p 0x1344739c294a),(1667,p 0x4210)] ?_
  decide +kernel

theorem step29885 : Forces 13 101 9 [1,4,0,7,0,3,0,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step63535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63536⟩, True.intro⟩, step63537⟩, True.intro⟩, step63538⟩, step63539⟩, step63540⟩, step63541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13747 : Forces 13 101 8 [1,4,0,7,0,3,0,0,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29885
  decide +kernel

end Pure13L101
