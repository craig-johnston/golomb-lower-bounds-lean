import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9332 : Forces 13 101 7 [0,1,0,0,0,0,0,0,4,0,3,2] [6] Required := by
  refine priced 18 [(1,p 0x193149329a689e58a310b),(1,p 0x193149269a279a4883109),(1,p 0x314a2689e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step47924 : Forces 13 101 9 [6,1,0,0,0,0,0,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step47925 : Forces 13 101 9 [6,1,8,0,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x64c524aa679e68a41852082902),(1,p 0x64c5249a679a58841842082102),(2,p 0x64b5249a679a58841842082102),(1,p 0x64b5249a279a58841842082102),(1,p 0x325a924d13cd2c420c2104),(10,p 0x2279a294a)] ?_
  decide +kernel

theorem step47926 : Forces 13 101 9 [6,1,0,8,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x64c524ca69a239482c518828c2),(666,p 0x64c5249a689e314824418820c2)] ?_
  decide +kernel

theorem step98144 : Forces 13 101 10 [6,1,0,0,8,0,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step98145 : Forces 13 101 10 [6,1,9,0,8,0,0,0,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x3262926534c731468a41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step98146 : Forces 13 101 10 [6,1,0,9,8,0,0,0,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x3262926534c731439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step164198 : Forces 13 101 11 [6,1,0,0,8,9,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step164199 : Forces 13 101 11 [6,1,10,0,8,9,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step164200 : Forces 13 101 11 [6,1,0,10,8,9,0,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932a92730939439c834618828c2),(1,p 0xc98a4934c739839ca24418818c2)] ?_
  decide +kernel

theorem step251136 : Forces 13 101 12 [6,1,0,0,8,9,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step403215 : Forces 13 101 14 [6,1,11,0,8,9,10,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403216 : Forces 13 101 14 [6,1,11,13,8,9,10,0,4,0,3,2] [] Required := by
  refine priced 10002 [(441,p 0x64c524c9283894184a0a),(147,p 0x32629264941c4a0c),(687,p 0x3262924c941c420c),(49,p 0x64c5244a10),(147,p 0x54a5244a10)] ?_
  decide +kernel

theorem step403217 : Forces 13 101 14 [6,1,11,0,8,9,10,13,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step403218 : Forces 13 101 14 [6,1,11,0,8,9,10,0,4,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step347835 : Forces 13 101 13 [6,1,11,0,8,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step403215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403217⟩, True.intro⟩, step403218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251137 : Forces 13 101 12 [6,1,11,0,8,9,10,0,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step347835
  decide +kernel

theorem step251138 : Forces 13 101 12 [6,1,0,11,8,9,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step251139 : Forces 13 101 12 [6,1,0,0,8,9,10,11,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x326292314818a38f34618828c2)] ?_
  decide +kernel

theorem step251140 : Forces 13 101 12 [6,1,0,0,8,9,10,0,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step164201 : Forces 13 101 11 [6,1,0,0,8,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step251136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251137⟩, step251138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251139⟩, True.intro⟩, step251140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164202 : Forces 13 101 11 [6,1,0,0,8,9,0,10,4,0,3,2] [] Required := by
  refine priced 10003 [(351,p 0x19314918a41524e612728f34618828c2),(702,p 0x19314918a41324e610728d2c518820c2),(175,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step164203 : Forces 13 101 11 [6,1,0,0,8,9,0,0,4,10,3,2] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step98147 : Forces 13 101 10 [6,1,0,0,8,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step164198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164199⟩, step164200⟩, True.intro⟩, True.intro⟩, step164201⟩, step164202⟩, True.intro⟩, step164203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164204 : Forces 13 101 11 [6,1,0,0,8,0,9,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step164205 : Forces 13 101 11 [6,1,10,0,8,0,9,0,4,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0x193149324a0e4c731468a41852082102),(667,p 0x193149264a0e44731468a41852082102),(500,p 0xc98a49325071e398a2c420c2104),(1667,p 0x8420318c)] ?_
  decide +kernel

theorem step164206 : Forces 13 101 11 [6,1,0,10,8,0,9,0,4,0,3,2] [] Required := by
  refine priced 10004 [(426,p 0x19314932520e4c831439882c518828c2),(638,p 0x1931492a4a0e4c731439882c518820c2),(213,p 0x193149264a0e3c7314318824418818c2)] ?_
  decide +kernel

theorem step251141 : Forces 13 101 12 [6,1,0,0,8,10,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step251142 : Forces 13 101 12 [6,1,11,0,8,10,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step251143 : Forces 13 101 12 [6,1,0,11,8,10,9,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step251144 : Forces 13 101 12 [6,1,0,0,8,10,9,11,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x326292314818a38f34618828c2)] ?_
  decide +kernel

theorem step251145 : Forces 13 101 12 [6,1,0,0,8,10,9,0,4,11,3,2] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step164207 : Forces 13 101 11 [6,1,0,0,8,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step251141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251142⟩, step251143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251144⟩, True.intro⟩, step251145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164208 : Forces 13 101 11 [6,1,0,0,8,0,9,10,4,0,3,2] [] Required := by
  refine priced 9997 [(208,p 0x19314918a40c51c992629134618828c2),(625,p 0x19314918a40c51c992628f2c518828c2),(1042,p 0x631848e18c4)] ?_
  decide +kernel

theorem step164209 : Forces 13 101 11 [6,1,0,0,8,0,9,0,4,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step98148 : Forces 13 101 10 [6,1,0,0,8,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step164204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164205⟩, step164206⟩, True.intro⟩, step164207⟩, True.intro⟩, step164208⟩, True.intro⟩, step164209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98149 : Forces 13 101 10 [6,1,0,0,8,0,0,9,4,0,3,2] [] Required := by
  refine priced 49 [(2,p 0x32629231482e992628f34618828c2),(1,p 0x326292314826990628d2c518828c2),(2,p 0x326292314826990628d2c518820c2),(1,p 0xf18c60e18c4)] ?_
  decide +kernel

theorem step98150 : Forces 13 101 10 [6,1,0,0,8,0,0,0,4,9,3,2] [] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step47927 : Forces 13 101 9 [6,1,0,0,8,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step98144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98145⟩, step98146⟩, True.intro⟩, step98147⟩, step98148⟩, step98149⟩, True.intro⟩, step98150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98151 : Forces 13 101 10 [6,1,0,0,0,8,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step98152 : Forces 13 101 10 [6,1,9,0,0,8,0,0,4,0,3,2] [] Required := by
  refine priced 10001 [(244,p 0x32629265324e62268a41852082102),(488,p 0x32629255320e61e68a41852082102),(488,p 0x3262924d320e61e68841842082102),(243,p 0x3262924d11ce61a58841842082102),(1464,p 0x44739c294a)] ?_
  decide +kernel

theorem step98153 : Forces 13 101 10 [6,1,0,9,0,8,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x32629265324e62239482c518828c2),(666,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step164210 : Forces 13 101 11 [6,1,0,0,9,8,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step164211 : Forces 13 101 11 [6,1,10,0,9,8,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step164212 : Forces 13 101 11 [6,1,0,10,9,8,0,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932a92730939439c834618828c2),(1,p 0xc98a4934c739839ca24418818c2)] ?_
  decide +kernel

theorem step251146 : Forces 13 101 12 [6,1,0,0,9,8,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step251147 : Forces 13 101 12 [6,1,11,0,9,8,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step251148 : Forces 13 101 12 [6,1,0,11,9,8,10,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x64c524c928389418420a2c518828c2),(666,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step251149 : Forces 13 101 12 [6,1,0,0,9,8,10,11,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x326292314818a38f34618828c2)] ?_
  decide +kernel

theorem step251150 : Forces 13 101 12 [6,1,0,0,9,8,10,0,4,11,3,2] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step164213 : Forces 13 101 11 [6,1,0,0,9,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step251146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251147⟩, step251148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251149⟩, True.intro⟩, step251150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164214 : Forces 13 101 11 [6,1,0,0,9,8,0,10,4,0,3,2] [] Required := by
  refine priced 10003 [(351,p 0x19314918a41524e612728f34618828c2),(702,p 0x19314918a41324e610728d2c518820c2),(175,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step164215 : Forces 13 101 11 [6,1,0,0,9,8,0,0,4,10,3,2] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step98154 : Forces 13 101 10 [6,1,0,0,9,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step164210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164211⟩, step164212⟩, True.intro⟩, True.intro⟩, step164213⟩, step164214⟩, True.intro⟩, step164215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164216 : Forces 13 101 11 [6,1,0,0,0,8,9,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step164217 : Forces 13 101 11 [6,1,10,0,0,8,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step164218 : Forces 13 101 11 [6,1,0,10,0,8,9,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e25062239482c518828c2),(666,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step251151 : Forces 13 101 12 [6,1,0,0,10,8,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step251152 : Forces 13 101 12 [6,1,11,0,10,8,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step251153 : Forces 13 101 12 [6,1,0,11,10,8,9,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x64c524c928389418420a2c518828c2),(666,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step251154 : Forces 13 101 12 [6,1,0,0,10,8,9,11,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x326292314818a38f34618828c2)] ?_
  decide +kernel

theorem step251155 : Forces 13 101 12 [6,1,0,0,10,8,9,0,4,11,3,2] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step164219 : Forces 13 101 11 [6,1,0,0,10,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step251151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251152⟩, step251153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251154⟩, True.intro⟩, step251155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164220 : Forces 13 101 11 [6,1,0,0,0,8,9,10,4,0,3,2] [] Required := by
  refine priced 9999 [(588,p 0xc98a48c520528e4cf2c518828c2),(588,p 0x64c52452903cd24418820c2),(393,p 0x2c91c318818c2),(196,p 0x162108)] ?_
  decide +kernel

theorem step164221 : Forces 13 101 11 [6,1,0,0,0,8,9,0,4,10,3,2] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step98155 : Forces 13 101 10 [6,1,0,0,0,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step164216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164217⟩, step164218⟩, step164219⟩, True.intro⟩, True.intro⟩, step164220⟩, True.intro⟩, step164221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98156 : Forces 13 101 10 [6,1,0,0,0,8,0,9,4,0,3,2] [] Required := by
  refine priced 10002 [(286,p 0x32629231482a49cc4cf34618828c2),(571,p 0x32629231482649cc44d2c518820c2),(286,p 0x32629229482649cc3cd24418820c2),(286,p 0x1ce71648e18c4)] ?_
  decide +kernel

theorem step98157 : Forces 13 101 10 [6,1,0,0,0,8,0,0,4,9,3,2] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47928 : Forces 13 101 9 [6,1,0,0,0,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step98151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98152⟩, step98153⟩, step98154⟩, True.intro⟩, step98155⟩, step98156⟩, True.intro⟩, step98157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98158 : Forces 13 101 10 [6,1,0,0,0,0,8,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step98159 : Forces 13 101 10 [6,1,9,0,0,0,8,0,4,0,3,2] [] Required := by
  refine priced 10002 [(313,p 0x3262924c941c89e68a41852082102),(624,p 0x3262924c941c89e58a41852082102),(313,p 0x3262924c941c89e58841842082102),(313,p 0x193149264a0e44f2c420c2104),(312,p 0x5a944c841c7962108),(1250,p 0x21081a294a)] ?_
  decide +kernel

theorem step98160 : Forces 13 101 10 [6,1,0,9,0,0,8,0,4,0,3,2] [] Required := by
  refine priced 9999 [(444,p 0x32629264a41c9a239482c518828c2),(223,p 0x32629254941c9a239482c518820c2),(111,p 0x3262924c941c89e31482c518820c2),(555,p 0x3262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step164222 : Forces 13 101 11 [6,1,0,0,9,0,8,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step164223 : Forces 13 101 11 [6,1,10,0,9,0,8,0,4,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0x193149324a0e4c731468a41852082102),(667,p 0x193149264a0e44731468a41852082102),(500,p 0xc98a49325071e398a2c420c2104),(1667,p 0x8420318c)] ?_
  decide +kernel

theorem step164224 : Forces 13 101 11 [6,1,0,10,9,0,8,0,4,0,3,2] [] Required := by
  refine priced 10004 [(426,p 0x19314932520e4c831439882c518828c2),(638,p 0x1931492a4a0e4c731439882c518820c2),(213,p 0x193149264a0e3c7314318824418818c2)] ?_
  decide +kernel

theorem step251156 : Forces 13 101 12 [6,1,0,0,9,10,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step251157 : Forces 13 101 12 [6,1,11,0,9,10,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step251158 : Forces 13 101 12 [6,1,0,11,9,10,8,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x64c524c928389418420a2c518828c2),(666,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step251159 : Forces 13 101 12 [6,1,0,0,9,10,8,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step251160 : Forces 13 101 12 [6,1,0,0,9,10,8,0,4,11,3,2] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step164225 : Forces 13 101 11 [6,1,0,0,9,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step251156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251157⟩, step251158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251159⟩, True.intro⟩, step251160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164226 : Forces 13 101 11 [6,1,0,0,9,0,8,10,4,0,3,2] [] Required := by
  refine priced 9997 [(208,p 0x19314918a40c51c992629134618828c2),(625,p 0x19314918a40c51c992628f2c518828c2),(1042,p 0x631848e18c4)] ?_
  decide +kernel

theorem step164227 : Forces 13 101 11 [6,1,0,0,9,0,8,0,4,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step98161 : Forces 13 101 10 [6,1,0,0,9,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step164222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164223⟩, step164224⟩, True.intro⟩, step164225⟩, True.intro⟩, step164226⟩, True.intro⟩, step164227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164228 : Forces 13 101 11 [6,1,0,0,0,9,8,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step164229 : Forces 13 101 11 [6,1,10,0,0,9,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step164230 : Forces 13 101 11 [6,1,0,10,0,9,8,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e25062239482c518828c2),(666,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step251161 : Forces 13 101 12 [6,1,0,0,10,9,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step251162 : Forces 13 101 12 [6,1,11,0,10,9,8,0,4,0,3,2] [] Required := by
  refine priced 20 [(2,p 0x64c524a92838941868a41852082102),(1,p 0x3262924c941c420c2c420c2104),(1,p 0x4210)] ?_
  decide +kernel

theorem step251163 : Forces 13 101 12 [6,1,0,11,10,9,8,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x64c524c928389418420a2c518828c2),(666,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step251164 : Forces 13 101 12 [6,1,0,0,10,9,8,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step251165 : Forces 13 101 12 [6,1,0,0,10,9,8,0,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step164231 : Forces 13 101 11 [6,1,0,0,10,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step251161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251162⟩, step251163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251164⟩, True.intro⟩, step251165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164232 : Forces 13 101 11 [6,1,0,0,0,9,8,10,4,0,3,2] [] Required := by
  refine priced 9999 [(588,p 0xc98a48c520528e4cf2c518828c2),(588,p 0x64c52452903cd24418820c2),(393,p 0x2c91c318818c2),(196,p 0x162108)] ?_
  decide +kernel

theorem step164233 : Forces 13 101 11 [6,1,0,0,0,9,8,0,4,10,3,2] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step98162 : Forces 13 101 10 [6,1,0,0,0,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step164228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164229⟩, step164230⟩, step164231⟩, True.intro⟩, True.intro⟩, step164232⟩, True.intro⟩, step164233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98163 : Forces 13 101 10 [6,1,0,0,0,0,8,9,4,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x326292314818a3934cf2c518828c2),(769,p 0xa52879648e18c4),(770,p 0x69648e18c4)] ?_
  decide +kernel

theorem step98164 : Forces 13 101 10 [6,1,0,0,0,0,8,0,4,9,3,2] [] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step47929 : Forces 13 101 9 [6,1,0,0,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step98158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98159⟩, step98160⟩, step98161⟩, step98162⟩, True.intro⟩, step98163⟩, True.intro⟩, step98164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47930 : Forces 13 101 9 [6,1,0,0,0,0,0,8,4,0,3,2] [] Required := by
  refine priced 9999 [(772,p 0x64c52462904d344f2c518828c2),(37,p 0x64c52462904d33cd24418820c2),(110,p 0x64c5245a904d33cd24418820c2),(37,p 0x64c5245a904d13cd24418820c2),(73,p 0x3262924d13cd24418820c2),(147,p 0x3262924d13cb24418818c2),(37,p 0x3262924d134b24418818c2),(294,p 0x3cd14a50e18c4)] ?_
  decide +kernel

theorem step47931 : Forces 13 101 9 [6,1,0,0,0,0,0,0,4,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x194d344f2c518828c2),(1,p 0x134d13cd24418820c2),(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step20910 : Forces 13 101 8 [6,1,0,0,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step47924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47925⟩, step47926⟩, step47927⟩, step47928⟩, step47929⟩, step47930⟩, True.intro⟩, step47931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9333 : Forces 13 101 7 [6,1,0,0,0,0,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20910
  decide +kernel

theorem step9334 : Forces 13 101 7 [0,1,6,0,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0xc98a4994d344d18830a410b),(555,p 0xc98a4934d13cb1483084109),(556,p 0xc5289a279e4884187),(3333,p 0x3)] ?_
  decide +kernel

theorem step9335 : Forces 13 101 7 [0,1,0,6,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0xc98a4994d344729058a310b),(666,p 0xc98a4934d13c62904883109),(4000,p 0x3)] ?_
  decide +kernel

theorem step9336 : Forces 13 101 7 [0,1,0,0,6,0,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(247,p 0xc98a49965324c51e68c310d),(123,p 0xc98a4994d324c51e68c310d),(247,p 0xc98a4994d324c51e68a310b),(618,p 0xc98a4934cf1cc5165863107),(4197,p 0x3)] ?_
  decide +kernel

theorem step9337 : Forces 13 101 7 [0,1,0,0,0,6,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(441,p 0xc98a4994c939899e68c3109),(147,p 0xc98a4994c939879a4883109),(687,p 0xc98a4934c839879a4883109),(49,p 0xc98a4933c739879a3863107),(147,p 0x1529492678e73062943863107),(3823,p 0x3)] ?_
  decide +kernel

theorem step9338 : Forces 13 101 7 [0,1,0,0,0,0,6,0,4,0,3,2] [] Required := by
  refine priced 10001 [(435,p 0xc98a49929072699e68c310b),(217,p 0xc98a49525072679a58a3109),(218,p 0xc98a49525072679a4883109),(434,p 0xc98a49325071e7964883107),(1305,p 0x5),(2174,p 0x3)] ?_
  decide +kernel

theorem step9339 : Forces 13 101 7 [0,1,0,0,0,0,0,6,4,0,3,2] [] Required := by
  refine priced 10001 [(435,p 0xc98a48c520aa699e68c310b),(217,p 0xc98a48a5209a679a58a3109),(218,p 0xc98a48a5209a679a4883109),(434,p 0x64c52499e7964883107),(1305,p 0x5),(2174,p 0x3)] ?_
  decide +kernel

theorem step9340 : Forces 13 101 7 [0,1,0,0,0,0,0,0,4,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x329a689e58a310b),(1,p 0x269a279a4883109),(1,p 0x2689e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step3553 : Forces 13 101 6 [0,1,0,0,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step9332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step9333⟩, True.intro⟩, step9334⟩, step9335⟩, step9336⟩, step9337⟩, step9338⟩, step9339⟩, True.intro⟩, step9340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1140 : Forces 13 101 5 [0,1,0,0,0,0,0,0,4,0,3,2] [] Required := by
  refine advance 10 12 ?_ step3553
  decide +kernel

theorem step1141 : Forces 13 101 5 [0,1,0,0,0,0,0,0,0,4,3,2] [] Required := by
  refine priced 9999 [(190,p 0xcb2cae89e68c310b),(286,p 0xca69a279a4883109),(667,p 0xca689e6964883107),(286,p 0x9a689e6963863107),(666,p 0x9a289e6963863107),(572,p 0x9a279a5884205),(285,p 0x1321081a5884205),(96,p 0x21081a5884205),(476,p 0x84205884205),(95,p 0x108405)] ?_
  decide +kernel

theorem step32 : Forces 13 101 3 [0,0,1,0,0,0,0,0,0,0,0,0] [2] Required := by
  refine priced 18 [(1,p 0x32cb2cb29a689e29062cb),(1,p 0x32cb2ca69a279a2106249),(1,p 0xcb2ca69a279a29081c7),(6,p 0x18c603)] ?_
  decide +kernel

theorem step258 : Forces 13 101 4 [2,0,1,0,0,0,0,0,0,0,0,0] [3] Required := by
  refine priced 18 [(1,p 0x196596594d344f1483162882),(1,p 0x196596534d13cd1083122082),(1,p 0x6596534d13cd14840e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step259 : Forces 13 101 4 [2,3,1,0,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 10001 [(251,p 0xcb2cb2caa9a268c41862082902),(171,p 0xcb2cb2ca69a268c41862082902),(251,p 0xcb2cb2aa689e58a41852082902),(164,p 0xcb2cb29a689e58a41852082102),(178,p 0xcb2caa9a689e58841842082102),(98,p 0xcb2caa9a289a58841842082102),(7,p 0x6596554d144d2c420c2104),(171,p 0x6596554d144d24420c2104),(181,p 0xcb2caa9a279a2108),(101,p 0xcb2ca69a279a2108),(4,p 0x32cb29a289e314a),(177,p 0x32cae9a289e314a),(321,p 0xc98b5894a479a294a),(1988,p 0x6318)] ?_
  decide +kernel

theorem step260 : Forces 13 101 4 [2,0,1,3,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 18 [(1,p 0xcb2cb2ca69a2394814a3162882),(1,p 0x6596594d344f18a4122082),(1,p 0x6596534d13cd14a40e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step261 : Forces 13 101 4 [2,0,1,0,3,0,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(313,p 0xcb2cb2cae992628f1c831a2882),(312,p 0xcb2cb2ca6890628d1883162882),(78,p 0xcb2cb29a6890628b1483162882),(547,p 0xcb2caa9a678e628b14830e1882),(313,p 0x196594d13cd18c50e1882),(156,p 0x65955344f18c60e1882),(468,p 0x325ad6)] ?_
  decide +kernel

theorem step262 : Forces 13 101 4 [2,0,1,0,0,3,0,0,0,0,0,0] [] Required := by
  refine priced 10002 [(244,p 0xcb2cb2ca649cc4cf1c831a3082),(488,p 0xcb2cb2ba649cc44d1883122082),(366,p 0xcb2caa9a241cc3c91083122082),(122,p 0xcb2caa9a241cc3c910830e1882),(487,p 0xcb2caa99e39cc34910830e1882),(732,p 0x325ad6)] ?_
  decide +kernel

theorem step263 : Forces 13 101 4 [2,0,1,0,0,0,3,0,0,0,0,0] [] Required := by
  refine priced 10 [(1,p 0xcb2cb299283913cb1483122082),(1,p 0xcb2caa99283913cb14830e1882)] ?_
  decide +kernel

theorem step264 : Forces 13 101 4 [2,0,1,0,0,0,0,3,0,0,0,0] [] Required := by
  refine priced 10002 [(411,p 0xcb2cb2625055344d1883162882),(222,p 0xcb2cb262504d344d1883162882),(126,p 0xcb2cb25a504d144d1483162882),(159,p 0xcb2cae52504d144b1483162882),(601,p 0xcb2ca64a5045134910830e1882),(32,p 0xcb2ca64a5044d2c910830e1882),(31,p 0x32caa4a5244d14a50e1882),(665,p 0x325ad6)] ?_
  decide +kernel

theorem step265 : Forces 13 101 4 [2,0,1,0,0,0,0,0,3,0,0,0] [] Required := by
  refine priced 10001 [(166,p 0xcb2c98a4995d34cf1c831a2882),(470,p 0xcb2c98a4994d33cd1883162882),(9,p 0xcb2c98a4974d33cd1483122082),(46,p 0xcb2c98a4934d33cd1483122082),(9,p 0xcb2c98a4934d33cb1483122082),(461,p 0xcb2c98a4934d33cb1483121882),(10,p 0xcb2c98a4934d13cb1483121882),(46,p 0xcb2c98a4934d13cb1083121882),(9,p 0xcb2c98a4934cf3cb1083121882),(64,p 0xcb2c98a4933cf34910830e1882),(369,p 0x3262d63cd14a50e1882),(74,p 0x325ad6)] ?_
  decide +kernel

theorem step266 : Forces 13 101 4 [2,0,1,0,0,0,0,0,0,3,0,0] [] Required := by
  refine priced 10000 [(48,p 0xcb262d46595d54d120831a3082),(104,p 0xcb262d46595d54cf1c831a3082),(48,p 0xcb262d46595d544f1c831a3082),(19,p 0xcb262d46595d144f1c83162882),(200,p 0xcb262d46595d144d1883162882),(200,p 0xcb262d465955144d1883162882),(19,p 0xcb262d465755144d1883162882),(19,p 0xcb262d46574513cd1483162882),(57,p 0xcb262d46574513cb1483122082),(38,p 0xcb262d46554513cb1483122082),(19,p 0xcb262d455545134b1483122082),(915,p 0xcb262d455144f34910830e1882)] ?_
  decide +kernel

end Pure13L101
