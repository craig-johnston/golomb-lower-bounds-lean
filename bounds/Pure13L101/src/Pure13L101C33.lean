import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10461 : Forces 13 101 8 [1,2,0,0,0,0,0,0,4,0,6,5] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step10462 : Forces 13 101 8 [1,2,7,0,0,0,0,0,4,0,6,5] [] Required := by
  refine priced 10002 [(163,p 0x64c524caa9a268a41852082902),(406,p 0x64c524ba689e68a41852082902),(244,p 0x64c5249a689e58841842082102),(81,p 0x64b5249a689e58841842082102),(407,p 0x64b5249a679e58841842082102),(244,p 0x64b52499e79a58841842082102),(1626,p 0x2279a294a)] ?_
  decide +kernel

theorem step10463 : Forces 13 101 8 [1,2,0,7,0,0,0,0,4,0,6,5] [] Required := by
  refine priced 16 [(1,p 0x64c524ba699e39482c518828c2),(1,p 0x64c524ba699e39482c418820c2)] ?_
  decide +kernel

theorem step22319 : Forces 13 101 9 [1,2,0,0,7,0,0,0,4,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step22320 : Forces 13 101 9 [1,2,8,0,7,0,0,0,4,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step22321 : Forces 13 101 9 [1,2,0,8,7,0,0,0,4,0,6,5] [] Required := by
  refine priced 9999 [(370,p 0x3262926554c831439882c518828c2),(741,p 0x3262925d34c731439882c518828c2),(370,p 0x294a1e318c)] ?_
  decide +kernel

theorem step50255 : Forces 13 101 10 [1,2,0,0,7,8,0,0,4,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step50256 : Forces 13 101 10 [1,2,9,0,7,8,0,0,4,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100905 : Forces 13 101 11 [1,2,0,9,7,8,0,0,4,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step100906 : Forces 13 101 11 [1,2,10,9,7,8,0,0,4,0,6,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step253273 : Forces 13 101 13 [1,2,0,9,7,8,10,0,4,0,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253274 : Forces 13 101 13 [1,2,12,9,7,8,10,0,4,0,6,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step253275 : Forces 13 101 13 [1,2,0,9,7,8,10,12,4,0,6,5] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step253276 : Forces 13 101 13 [1,2,0,9,7,8,10,0,4,12,6,5] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step165920 : Forces 13 101 12 [1,2,0,9,7,8,10,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step253273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253275⟩, True.intro⟩, step253276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100907 : Forces 13 101 11 [1,2,0,9,7,8,10,0,4,0,6,5] [] Required := by
  refine advance 10 12 ?_ step165920
  decide +kernel

theorem step100908 : Forces 13 101 11 [1,2,0,9,7,8,0,10,4,0,6,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step100909 : Forces 13 101 11 [1,2,0,9,7,8,0,0,4,10,6,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step50257 : Forces 13 101 10 [1,2,0,9,7,8,0,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step100905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100907⟩, step100908⟩, True.intro⟩, step100909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100910 : Forces 13 101 11 [1,2,0,0,7,8,9,0,4,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step404021 : Forces 13 101 15 [1,2,10,0,7,8,9,0,4,0,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404022 : Forces 13 101 15 [1,2,10,14,7,8,9,0,4,0,6,5] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step404023 : Forces 13 101 15 [1,2,10,0,7,8,9,14,4,0,6,5] [] Required := by
  refine priced 16 [(1,p 0x19314918a40a51c78c41862083102),(3,p 0x54a5242108)] ?_
  decide +kernel

theorem step404024 : Forces 13 101 15 [1,2,10,0,7,8,9,0,4,14,6,5] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step349148 : Forces 13 101 14 [1,2,10,0,7,8,9,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step404021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404023⟩, True.intro⟩, step404024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253277 : Forces 13 101 13 [1,2,10,0,7,8,9,0,4,0,6,5] [] Required := by
  refine advance 0 3 ?_ step349148
  decide +kernel

theorem step165921 : Forces 13 101 12 [1,2,10,0,7,8,9,0,4,0,6,5] [] Required := by
  refine advance 1 3 ?_ step253277
  decide +kernel

theorem step100911 : Forces 13 101 11 [1,2,10,0,7,8,9,0,4,0,6,5] [] Required := by
  refine advance 10 12 ?_ step165921
  decide +kernel

theorem step100912 : Forces 13 101 11 [1,2,0,10,7,8,9,0,4,0,6,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step100913 : Forces 13 101 11 [1,2,0,0,7,8,9,10,4,0,6,5] [] Required := by
  refine priced 10003 [(526,p 0x326292314814a38f2c518828c2),(527,p 0x19314918a40d2c518828c2),(526,p 0x18c6)] ?_
  decide +kernel

theorem step100914 : Forces 13 101 11 [1,2,0,0,7,8,9,0,4,10,6,5] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step50258 : Forces 13 101 10 [1,2,0,0,7,8,9,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step100910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100911⟩, step100912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100913⟩, True.intro⟩, step100914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50259 : Forces 13 101 10 [1,2,0,0,7,8,0,9,4,0,6,5] [] Required := by
  refine priced 10001 [(370,p 0x19314918a41724e612728f34618830c2),(186,p 0x19314918a41524e612728f2c518828c2),(185,p 0x19314918a41524e612728d2c518828c2),(185,p 0x19314918a41324e610728d2c518828c2),(185,p 0x5ca52439ce1c318818c2)] ?_
  decide +kernel

theorem step50260 : Forces 13 101 10 [1,2,0,0,7,8,0,0,4,9,6,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step22322 : Forces 13 101 9 [1,2,0,0,7,8,0,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step50255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50256⟩, step50257⟩, True.intro⟩, True.intro⟩, step50258⟩, step50259⟩, True.intro⟩, step50260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50261 : Forces 13 101 10 [1,2,0,0,7,0,8,0,4,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step50262 : Forces 13 101 10 [1,2,9,0,7,0,8,0,4,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50263 : Forces 13 101 10 [1,2,0,9,7,0,8,0,4,0,6,5] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step100915 : Forces 13 101 11 [1,2,0,0,7,9,8,0,4,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step404025 : Forces 13 101 15 [1,2,10,0,7,9,8,0,4,0,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404026 : Forces 13 101 15 [1,2,10,14,7,9,8,0,4,0,6,5] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step432234 : Forces 13 101 16 [1,2,10,0,7,9,8,14,4,0,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432235 : Forces 13 101 16 [1,2,10,15,7,9,8,14,4,0,6,5] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step432236 : Forces 13 101 16 [1,2,10,0,7,9,8,14,4,15,6,5] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step404027 : Forces 13 101 15 [1,2,10,0,7,9,8,14,4,0,6,5] [] Required := by
  refine splitGap ?_ step432234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404028 : Forces 13 101 15 [1,2,10,0,7,9,8,0,4,14,6,5] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step349149 : Forces 13 101 14 [1,2,10,0,7,9,8,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step404025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404027⟩, True.intro⟩, step404028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253278 : Forces 13 101 13 [1,2,10,0,7,9,8,0,4,0,6,5] [] Required := by
  refine advance 0 3 ?_ step349149
  decide +kernel

theorem step165922 : Forces 13 101 12 [1,2,10,0,7,9,8,0,4,0,6,5] [] Required := by
  refine advance 1 3 ?_ step253278
  decide +kernel

theorem step100916 : Forces 13 101 11 [1,2,10,0,7,9,8,0,4,0,6,5] [] Required := by
  refine advance 10 12 ?_ step165922
  decide +kernel

theorem step100917 : Forces 13 101 11 [1,2,0,10,7,9,8,0,4,0,6,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step100918 : Forces 13 101 11 [1,2,0,0,7,9,8,10,4,0,6,5] [] Required := by
  refine priced 10003 [(526,p 0x326292314814a38f2c518828c2),(527,p 0x19314918a40d2c518828c2),(526,p 0x18c6)] ?_
  decide +kernel

theorem step100919 : Forces 13 101 11 [1,2,0,0,7,9,8,0,4,10,6,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step50264 : Forces 13 101 10 [1,2,0,0,7,9,8,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step100915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100916⟩, step100917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100918⟩, True.intro⟩, step100919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50265 : Forces 13 101 10 [1,2,0,0,7,0,8,9,4,0,6,5] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step50266 : Forces 13 101 10 [1,2,0,0,7,0,8,0,4,9,6,5] [] Required := by
  refine priced 10002 [(111,p 0x64b41c990628f2c518828c2),(556,p 0x5ca41c88e628f2c518828c2),(222,p 0x54a41c88e628f24418820c2),(889,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22323 : Forces 13 101 9 [1,2,0,0,7,0,8,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step50261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50262⟩, step50263⟩, True.intro⟩, step50264⟩, True.intro⟩, step50265⟩, True.intro⟩, step50266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22324 : Forces 13 101 9 [1,2,0,0,7,0,0,8,4,0,6,5] [] Required := by
  refine priced 10000 [(270,p 0x32629231482a992628f34618830c2),(451,p 0x32629231482a992628d2c518828c2),(270,p 0x32629231482a990628d2c518828c2),(90,p 0xa52879a318a1c318818c2)] ?_
  decide +kernel

theorem step22325 : Forces 13 101 9 [1,2,0,0,7,0,0,0,4,8,6,5] [] Required := by
  refine priced 9998 [(533,p 0xcaa990628f2c518828c2),(400,p 0xaa678e628d2c418820c2),(267,p 0x9a278e628d1c318818c2),(267,p 0x9a278e628b1c318818c2),(266,p 0x99e78c628b1c318818c2)] ?_
  decide +kernel

theorem step10464 : Forces 13 101 8 [1,2,0,0,7,0,0,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step22319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22320⟩, step22321⟩, True.intro⟩, step22322⟩, step22323⟩, step22324⟩, True.intro⟩, step22325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22326 : Forces 13 101 9 [1,2,0,0,0,7,0,0,4,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22327 : Forces 13 101 9 [1,2,8,0,0,7,0,0,4,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step50267 : Forces 13 101 10 [1,2,0,8,0,7,0,0,4,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50268 : Forces 13 101 10 [1,2,9,8,0,7,0,0,4,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100920 : Forces 13 101 11 [1,2,0,8,9,7,0,0,4,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step100921 : Forces 13 101 11 [1,2,10,8,9,7,0,0,4,0,6,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step100922 : Forces 13 101 11 [1,2,0,8,9,7,10,0,4,0,6,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step100923 : Forces 13 101 11 [1,2,0,8,9,7,0,10,4,0,6,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step100924 : Forces 13 101 11 [1,2,0,8,9,7,0,0,4,10,6,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step50269 : Forces 13 101 10 [1,2,0,8,9,7,0,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step100920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100922⟩, step100923⟩, True.intro⟩, step100924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50270 : Forces 13 101 10 [1,2,0,8,0,7,9,0,4,0,6,5] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step50271 : Forces 13 101 10 [1,2,0,8,0,7,0,9,4,0,6,5] [] Required := by
  refine priced 10000 [(769,p 0x19314918a41524e622394834518828c2),(385,p 0x192d4914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step50272 : Forces 13 101 10 [1,2,0,8,0,7,0,0,4,9,6,5] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e394824418820c2),(834,p 0x55120e61e314824418820c2)] ?_
  decide +kernel

theorem step22328 : Forces 13 101 9 [1,2,0,8,0,7,0,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step50267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50268⟩, True.intro⟩, step50269⟩, True.intro⟩, step50270⟩, step50271⟩, True.intro⟩, step50272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50273 : Forces 13 101 10 [1,2,0,0,8,7,0,0,4,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step50274 : Forces 13 101 10 [1,2,9,0,8,7,0,0,4,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100925 : Forces 13 101 11 [1,2,0,9,8,7,0,0,4,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step100926 : Forces 13 101 11 [1,2,10,9,8,7,0,0,4,0,6,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step100927 : Forces 13 101 11 [1,2,0,9,8,7,10,0,4,0,6,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step100928 : Forces 13 101 11 [1,2,0,9,8,7,0,10,4,0,6,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step100929 : Forces 13 101 11 [1,2,0,9,8,7,0,0,4,10,6,5] [] Required := by
  refine priced 4 [(1,p 0x1544739839ca24318818c2)] ?_
  decide +kernel

theorem step50275 : Forces 13 101 10 [1,2,0,9,8,7,0,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step100925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100927⟩, step100928⟩, True.intro⟩, step100929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100930 : Forces 13 101 11 [1,2,0,0,8,7,9,0,4,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100931 : Forces 13 101 11 [1,2,10,0,8,7,9,0,4,0,6,5] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step253279 : Forces 13 101 13 [1,2,0,10,8,7,9,0,4,0,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253280 : Forces 13 101 13 [1,2,12,10,8,7,9,0,4,0,6,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step253281 : Forces 13 101 13 [1,2,0,10,8,7,9,12,4,0,6,5] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step253282 : Forces 13 101 13 [1,2,0,10,8,7,9,0,4,12,6,5] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step165923 : Forces 13 101 12 [1,2,0,10,8,7,9,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step253279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253281⟩, True.intro⟩, step253282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100932 : Forces 13 101 11 [1,2,0,10,8,7,9,0,4,0,6,5] [] Required := by
  refine advance 10 12 ?_ step165923
  decide +kernel

theorem step100933 : Forces 13 101 11 [1,2,0,0,8,7,9,10,4,0,6,5] [] Required := by
  refine priced 10003 [(526,p 0x326292314814a38f2c518828c2),(527,p 0x19314918a40d2c518828c2),(526,p 0x18c6)] ?_
  decide +kernel

theorem step100934 : Forces 13 101 11 [1,2,0,0,8,7,9,0,4,10,6,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step50276 : Forces 13 101 10 [1,2,0,0,8,7,9,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step100930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100931⟩, step100932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100933⟩, True.intro⟩, step100934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50277 : Forces 13 101 10 [1,2,0,0,8,7,0,9,4,0,6,5] [] Required := by
  refine priced 10001 [(370,p 0x19314918a41724e612728f34618830c2),(186,p 0x19314918a41524e612728f2c518828c2),(185,p 0x19314918a41524e612728d2c518828c2),(185,p 0x19314918a41324e610728d2c518828c2),(185,p 0x5ca52439ce1c318818c2)] ?_
  decide +kernel

theorem step50278 : Forces 13 101 10 [1,2,0,0,8,7,0,0,4,9,6,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step22329 : Forces 13 101 9 [1,2,0,0,8,7,0,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step50273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50274⟩, step50275⟩, True.intro⟩, True.intro⟩, step50276⟩, step50277⟩, True.intro⟩, step50278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50279 : Forces 13 101 10 [1,2,0,0,0,7,8,0,4,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step50280 : Forces 13 101 10 [1,2,9,0,0,7,8,0,4,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50281 : Forces 13 101 10 [1,2,0,9,0,7,8,0,4,0,6,5] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step100935 : Forces 13 101 11 [1,2,0,0,9,7,8,0,4,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100936 : Forces 13 101 11 [1,2,10,0,9,7,8,0,4,0,6,5] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step253283 : Forces 13 101 13 [1,2,0,10,9,7,8,0,4,0,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253284 : Forces 13 101 13 [1,2,12,10,9,7,8,0,4,0,6,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step253285 : Forces 13 101 13 [1,2,0,10,9,7,8,12,4,0,6,5] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step253286 : Forces 13 101 13 [1,2,0,10,9,7,8,0,4,12,6,5] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step165924 : Forces 13 101 12 [1,2,0,10,9,7,8,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step253283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253285⟩, True.intro⟩, step253286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100937 : Forces 13 101 11 [1,2,0,10,9,7,8,0,4,0,6,5] [] Required := by
  refine advance 10 12 ?_ step165924
  decide +kernel

theorem step100938 : Forces 13 101 11 [1,2,0,0,9,7,8,10,4,0,6,5] [] Required := by
  refine priced 10003 [(526,p 0x326292314814a38f2c518828c2),(527,p 0x19314918a40d2c518828c2),(526,p 0x18c6)] ?_
  decide +kernel

theorem step100939 : Forces 13 101 11 [1,2,0,0,9,7,8,0,4,10,6,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step50282 : Forces 13 101 10 [1,2,0,0,9,7,8,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step100935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100936⟩, step100937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100938⟩, True.intro⟩, step100939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50283 : Forces 13 101 10 [1,2,0,0,0,7,8,9,4,0,6,5] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step50284 : Forces 13 101 10 [1,2,0,0,0,7,8,0,4,9,6,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step22330 : Forces 13 101 9 [1,2,0,0,0,7,8,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step50279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50280⟩, step50281⟩, step50282⟩, True.intro⟩, True.intro⟩, step50283⟩, True.intro⟩, step50284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22331 : Forces 13 101 9 [1,2,0,0,0,7,0,8,4,0,6,5] [] Required := by
  refine priced 33 [(1,p 0x32629231482a49cc4cd2c518828c2),(2,p 0x3262922d482649cc44d2c518828c2),(1,p 0x32629229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step22332 : Forces 13 101 9 [1,2,0,0,0,7,0,0,4,8,6,5] [] Required := by
  refine priced 10 [(1,p 0xaa641cc3cd24418820c2),(1,p 0xaa239cc3cd24318818c2)] ?_
  decide +kernel

theorem step10465 : Forces 13 101 8 [1,2,0,0,0,7,0,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step22326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22327⟩, step22328⟩, step22329⟩, True.intro⟩, step22330⟩, step22331⟩, True.intro⟩, step22332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22333 : Forces 13 101 9 [1,2,0,0,0,0,7,0,4,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step22334 : Forces 13 101 9 [1,2,8,0,0,0,7,0,4,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step22335 : Forces 13 101 9 [1,2,0,8,0,0,7,0,4,0,6,5] [] Required := by
  refine priced 16 [(1,p 0x3262925ca41c99e39482c518828c2),(1,p 0x32629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step50285 : Forces 13 101 10 [1,2,0,0,8,0,7,0,4,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step50286 : Forces 13 101 10 [1,2,9,0,8,0,7,0,4,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50287 : Forces 13 101 10 [1,2,0,9,8,0,7,0,4,0,6,5] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step100940 : Forces 13 101 11 [1,2,0,0,8,9,7,0,4,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step404029 : Forces 13 101 15 [1,2,10,0,8,9,7,0,4,0,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404030 : Forces 13 101 15 [1,2,10,14,8,9,7,0,4,0,6,5] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step432237 : Forces 13 101 16 [1,2,10,0,8,9,7,14,4,0,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432238 : Forces 13 101 16 [1,2,10,15,8,9,7,14,4,0,6,5] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step432239 : Forces 13 101 16 [1,2,10,0,8,9,7,14,4,15,6,5] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step404031 : Forces 13 101 15 [1,2,10,0,8,9,7,14,4,0,6,5] [] Required := by
  refine splitGap ?_ step432237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404032 : Forces 13 101 15 [1,2,10,0,8,9,7,0,4,14,6,5] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step349150 : Forces 13 101 14 [1,2,10,0,8,9,7,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step404029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404031⟩, True.intro⟩, step404032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253287 : Forces 13 101 13 [1,2,10,0,8,9,7,0,4,0,6,5] [] Required := by
  refine advance 0 3 ?_ step349150
  decide +kernel

theorem step165925 : Forces 13 101 12 [1,2,10,0,8,9,7,0,4,0,6,5] [] Required := by
  refine advance 1 3 ?_ step253287
  decide +kernel

theorem step100941 : Forces 13 101 11 [1,2,10,0,8,9,7,0,4,0,6,5] [] Required := by
  refine advance 10 12 ?_ step165925
  decide +kernel

theorem step253288 : Forces 13 101 13 [1,2,0,10,8,9,7,0,4,0,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253289 : Forces 13 101 13 [1,2,12,10,8,9,7,0,4,0,6,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step253290 : Forces 13 101 13 [1,2,0,10,8,9,7,12,4,0,6,5] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step253291 : Forces 13 101 13 [1,2,0,10,8,9,7,0,4,12,6,5] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step165926 : Forces 13 101 12 [1,2,0,10,8,9,7,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step253288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253290⟩, True.intro⟩, step253291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100942 : Forces 13 101 11 [1,2,0,10,8,9,7,0,4,0,6,5] [] Required := by
  refine advance 10 12 ?_ step165926
  decide +kernel

theorem step100943 : Forces 13 101 11 [1,2,0,0,8,9,7,10,4,0,6,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step100944 : Forces 13 101 11 [1,2,0,0,8,9,7,0,4,10,6,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step50288 : Forces 13 101 10 [1,2,0,0,8,9,7,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step100940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100941⟩, step100942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100943⟩, True.intro⟩, step100944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50289 : Forces 13 101 10 [1,2,0,0,8,0,7,9,4,0,6,5] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step50290 : Forces 13 101 10 [1,2,0,0,8,0,7,0,4,9,6,5] [] Required := by
  refine priced 10002 [(111,p 0x64b41c990628f2c518828c2),(556,p 0x5ca41c88e628f2c518828c2),(222,p 0x54a41c88e628f24418820c2),(889,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22336 : Forces 13 101 9 [1,2,0,0,8,0,7,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step50285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50286⟩, step50287⟩, True.intro⟩, step50288⟩, True.intro⟩, step50289⟩, True.intro⟩, step50290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50291 : Forces 13 101 10 [1,2,0,0,0,8,7,0,4,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step50292 : Forces 13 101 10 [1,2,9,0,0,8,7,0,4,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50293 : Forces 13 101 10 [1,2,0,9,0,8,7,0,4,0,6,5] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step100945 : Forces 13 101 11 [1,2,0,0,9,8,7,0,4,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step404033 : Forces 13 101 15 [1,2,10,0,9,8,7,0,4,0,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404034 : Forces 13 101 15 [1,2,10,14,9,8,7,0,4,0,6,5] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step404035 : Forces 13 101 15 [1,2,10,0,9,8,7,14,4,0,6,5] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step404036 : Forces 13 101 15 [1,2,10,0,9,8,7,0,4,14,6,5] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step349151 : Forces 13 101 14 [1,2,10,0,9,8,7,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step404033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404035⟩, True.intro⟩, step404036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253292 : Forces 13 101 13 [1,2,10,0,9,8,7,0,4,0,6,5] [] Required := by
  refine advance 0 3 ?_ step349151
  decide +kernel

theorem step165927 : Forces 13 101 12 [1,2,10,0,9,8,7,0,4,0,6,5] [] Required := by
  refine advance 1 3 ?_ step253292
  decide +kernel

theorem step100946 : Forces 13 101 11 [1,2,10,0,9,8,7,0,4,0,6,5] [] Required := by
  refine advance 10 12 ?_ step165927
  decide +kernel

theorem step253293 : Forces 13 101 13 [1,2,0,10,9,8,7,0,4,0,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253294 : Forces 13 101 13 [1,2,12,10,9,8,7,0,4,0,6,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step253295 : Forces 13 101 13 [1,2,0,10,9,8,7,12,4,0,6,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step253296 : Forces 13 101 13 [1,2,0,10,9,8,7,0,4,12,6,5] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step165928 : Forces 13 101 12 [1,2,0,10,9,8,7,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step253293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253295⟩, True.intro⟩, step253296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100947 : Forces 13 101 11 [1,2,0,10,9,8,7,0,4,0,6,5] [] Required := by
  refine advance 10 12 ?_ step165928
  decide +kernel

theorem step100948 : Forces 13 101 11 [1,2,0,0,9,8,7,10,4,0,6,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step100949 : Forces 13 101 11 [1,2,0,0,9,8,7,0,4,10,6,5] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step50294 : Forces 13 101 10 [1,2,0,0,9,8,7,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step100945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100946⟩, step100947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100948⟩, True.intro⟩, step100949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50295 : Forces 13 101 10 [1,2,0,0,0,8,7,9,4,0,6,5] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step50296 : Forces 13 101 10 [1,2,0,0,0,8,7,0,4,9,6,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step22337 : Forces 13 101 9 [1,2,0,0,0,8,7,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step50291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50292⟩, step50293⟩, step50294⟩, True.intro⟩, True.intro⟩, step50295⟩, True.intro⟩, step50296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22338 : Forces 13 101 9 [1,2,0,0,0,0,7,8,4,0,6,5] [] Required := by
  refine priced 9999 [(625,p 0x326292314816a3934d12c518828c2),(208,p 0x326292314816a3933cd2c518828c2),(834,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step22339 : Forces 13 101 9 [1,2,0,0,0,0,7,0,4,8,6,5] [] Required := by
  refine priced 6 [(1,p 0xa9283913cd24418820c2)] ?_
  decide +kernel

theorem step10466 : Forces 13 101 8 [1,2,0,0,0,0,7,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step22333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22334⟩, step22335⟩, step22336⟩, step22337⟩, True.intro⟩, step22338⟩, True.intro⟩, step22339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10467 : Forces 13 101 8 [1,2,0,0,0,0,0,7,4,0,6,5] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step10468 : Forces 13 101 8 [1,2,0,0,0,0,0,0,4,7,6,5] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step4184 : Forces 13 101 7 [1,2,0,0,0,0,0,0,4,0,6,5] [] Required := by
  refine splitGap ?_ step10461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10462⟩, step10463⟩, step10464⟩, step10465⟩, step10466⟩, step10467⟩, True.intro⟩, step10468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1482 : Forces 13 101 6 [1,2,0,0,0,0,0,0,0,4,0,0] [5] Required := by
  refine priced 18 [(1,p 0xcb262d46594d344f2c518828c2),(1,p 0xcb262d46534d13cd24418820c2),(1,p 0xcb262d44d344f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step1483 : Forces 13 101 6 [1,2,5,0,0,0,0,0,0,4,0,0] [] Required := by
  refine priced 9999 [(96,p 0x659316a32baa9a278c41862083102),(385,p 0x659316a32aa689e68a41852082902),(384,p 0x659316a2e9a689e58841842082102),(289,p 0x659316a2a9a289e58841842082102),(384,p 0x659316a2a9a279a58841842082102),(1026,p 0x64c5ac9a679a294a),(353,p 0x64b5ac9a279a294a),(96,p 0x318c2279a294a),(352,p 0xc63079a294a)] ?_
  decide +kernel

theorem step1484 : Forces 13 101 6 [1,2,0,5,0,0,0,0,0,4,0,0] [] Required := by
  refine priced 10002 [(278,p 0x659316a32caa8a239482c518828c2),(278,p 0x659316a32baa8a239482c518828c2),(555,p 0x659316a32aa289e394824418820c2),(278,p 0x659316a2eaa289a314824418820c2),(278,p 0x1964b5a889e318c),(277,p 0x192d6b2239ce)] ?_
  decide +kernel

theorem step1485 : Forces 13 101 6 [1,2,0,0,5,0,0,0,0,4,0,0] [] Required := by
  refine priced 10000 [(133,p 0x659316a32caaa92628f34618830c2),(667,p 0x659316a32caa890628f2c518828c2),(800,p 0x659316a2a8a278c628b1c318818c2),(400,p 0x64b5ac318c)] ?_
  decide +kernel

theorem step1486 : Forces 13 101 6 [1,2,0,0,0,5,0,0,0,4,0,0] [] Required := by
  refine priced 10 [(1,p 0x659316a2eaa241cc3cd24418820c2),(1,p 0x659316a2eaa241cc3cd24318818c2)] ?_
  decide +kernel

end Pure13L101
