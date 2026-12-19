import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4167 : Forces 13 101 7 [1,2,0,0,0,0,0,0,4,0,5,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62cc98a4994d344f2c518828c2),(1,p 0x64c62cc98a4934d13cd24418820c2),(1,p 0x19318b18a51344f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step4168 : Forces 13 101 7 [1,2,6,0,0,0,0,0,4,0,5,0] [] Required := by
  refine priced 10000 [(317,p 0x32631664c524cae9a678c41862082902),(316,p 0x32631664c524ba69a268a41852082902),(453,p 0x32631664c5249a689e68841842082102),(90,p 0x19318b3262924d344f2c420c2104),(46,p 0x19318b3262924d13cf2c420c2104),(90,p 0x32631664b52499e79a2108),(45,p 0x64c62c79a294a)] ?_
  decide +kernel

theorem step4169 : Forces 13 101 7 [1,2,0,6,0,0,0,0,4,0,5,0] [] Required := by
  refine priced 9999 [(317,p 0x32631664c524cae9a6394834618828c2),(316,p 0x32631664c524ba69a231482c518828c2),(453,p 0x32631664c5249a689e314824418820c2),(90,p 0x32631664c5249a689e294824418818c2),(46,p 0x32631664c5249a279e294824418818c2),(90,p 0xc98c5992d492679e314a1c318818c2),(45,p 0x64c62c79a294a)] ?_
  decide +kernel

theorem step4170 : Forces 13 101 7 [1,2,0,0,6,0,0,0,4,0,5,0] [] Required := by
  refine priced 10000 [(317,p 0x32631664c524cae992628f34618828c2),(316,p 0x32631664c524ba6990628d2c518828c2),(453,p 0x32631664c5249a688e628d24418820c2),(90,p 0x32631664c5249a688e628b24418818c2),(46,p 0x32631664c5249a278e628b24418818c2),(90,p 0x32631664b52499e78c62891c318818c2),(45,p 0x19318b1e318c)] ?_
  decide +kernel

theorem step4171 : Forces 13 101 7 [1,2,0,0,0,6,0,0,4,0,5,0] [] Required := by
  refine priced 25 [(1,p 0x32631664c524cae51cc4cf34618830c2),(1,p 0x32631664c524aa641cc3cd24418820c2),(1,p 0x32631664c5249a641cc3cd24418820c2),(1,p 0xc630294a)] ?_
  decide +kernel

theorem step4172 : Forces 13 101 7 [1,2,0,0,0,0,6,0,4,0,5,0] [] Required := by
  refine priced 10003 [(513,p 0x32631664c524b9483934cf2c518828c2),(513,p 0x32631664c52499283913cd24418820c2),(85,p 0x32631664c52499283913cb24418820c2),(257,p 0x32631664c524992838f3cb24418820c2),(85,p 0x3263165ca524992838f3c91c318818c2)] ?_
  decide +kernel

theorem step4173 : Forces 13 101 7 [1,2,0,0,0,0,0,6,4,0,5,0] [] Required := by
  refine priced 10000 [(185,p 0x32631664c524629055344f2c518828c2),(741,p 0x32631664c52462904d344f2c518828c2),(185,p 0x32631664c5245a904d344924418820c2)] ?_
  decide +kernel

theorem step4174 : Forces 13 101 7 [1,2,0,0,0,0,0,0,4,6,5,0] [] Required := by
  refine priced 18 [(1,p 0x326316318a18c4994d344f2c518828c2),(1,p 0x326316318a18c4934d13cd24418820c2),(1,p 0x19318b18c51344f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step10429 : Forces 13 101 8 [1,2,0,0,0,0,0,0,4,0,5,6] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step10430 : Forces 13 101 8 [1,2,7,0,0,0,0,0,4,0,5,6] [] Required := by
  refine priced 10002 [(163,p 0x64c524caa9a268a41852082902),(406,p 0x64c524ba689e68a41852082902),(244,p 0x64c5249a689e58841842082102),(81,p 0x64b5249a689e58841842082102),(407,p 0x64b5249a679e58841842082102),(244,p 0x64b52499e79a58841842082102),(1626,p 0x2279a294a)] ?_
  decide +kernel

theorem step10431 : Forces 13 101 8 [1,2,0,7,0,0,0,0,4,0,5,6] [] Required := by
  refine priced 16 [(1,p 0x64c524ba699e39482c518828c2),(1,p 0x64c524ba699e39482c418820c2)] ?_
  decide +kernel

theorem step22249 : Forces 13 101 9 [1,2,0,0,7,0,0,0,4,0,5,6] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step22250 : Forces 13 101 9 [1,2,8,0,7,0,0,0,4,0,5,6] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step22251 : Forces 13 101 9 [1,2,0,8,7,0,0,0,4,0,5,6] [] Required := by
  refine priced 10000 [(741,p 0x3262926534c831439882c518828c2),(370,p 0x3262925d344731439882c518828c2),(370,p 0xa52879a318a)] ?_
  decide +kernel

theorem step50171 : Forces 13 101 10 [1,2,0,0,7,8,0,0,4,0,5,6] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step50172 : Forces 13 101 10 [1,2,9,0,7,8,0,0,4,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50173 : Forces 13 101 10 [1,2,0,9,7,8,0,0,4,0,5,6] [] Required := by
  refine priced 10002 [(185,p 0x19314932a94730939441c834618830c2),(371,p 0x19314932a92730839439c834618830c2),(555,p 0x1931492a990730739439c824418820c2)] ?_
  decide +kernel

theorem step100825 : Forces 13 101 11 [1,2,0,0,7,8,9,0,4,0,5,6] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100826 : Forces 13 101 11 [1,2,10,0,7,8,9,0,4,0,5,6] [] Required := by
  refine priced 10000 [(513,p 0xc98a499290712830941478c41862083102),(256,p 0x64c524a92838941868a41852082902),(1026,p 0xb94a4894202108)] ?_
  decide +kernel

theorem step100827 : Forces 13 101 11 [1,2,0,10,7,8,9,0,4,0,5,6] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step100828 : Forces 13 101 11 [1,2,0,0,7,8,9,10,4,0,5,6] [] Required := by
  refine priced 10004 [(333,p 0xc98a48c520628e314614a29134618830c2),(334,p 0x64c52462902d4714a31134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step100829 : Forces 13 101 11 [1,2,0,0,7,8,9,0,4,10,5,6] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step50174 : Forces 13 101 10 [1,2,0,0,7,8,9,0,4,0,5,6] [] Required := by
  refine splitGap ?_ step100825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100826⟩, step100827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100828⟩, True.intro⟩, step100829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50175 : Forces 13 101 10 [1,2,0,0,7,8,0,9,4,0,5,6] [] Required := by
  refine priced 10001 [(241,p 0x19314918a41724e612729134618830c2),(723,p 0x19314918a41524e610728d2c518828c2),(120,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step50176 : Forces 13 101 10 [1,2,0,0,7,8,0,0,4,9,5,6] [] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step22252 : Forces 13 101 9 [1,2,0,0,7,8,0,0,4,0,5,6] [] Required := by
  refine splitGap ?_ step50171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50172⟩, step50173⟩, True.intro⟩, True.intro⟩, step50174⟩, step50175⟩, True.intro⟩, step50176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50177 : Forces 13 101 10 [1,2,0,0,7,0,8,0,4,0,5,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step50178 : Forces 13 101 10 [1,2,9,0,7,0,8,0,4,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50179 : Forces 13 101 10 [1,2,0,9,7,0,8,0,4,0,5,6] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step100830 : Forces 13 101 11 [1,2,0,0,7,9,8,0,4,0,5,6] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step404001 : Forces 13 101 15 [1,2,10,0,7,9,8,0,4,0,5,6] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404002 : Forces 13 101 15 [1,2,10,14,7,9,8,0,4,0,5,6] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step432222 : Forces 13 101 16 [1,2,10,0,7,9,8,14,4,0,5,6] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432223 : Forces 13 101 16 [1,2,10,15,7,9,8,14,4,0,5,6] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step432224 : Forces 13 101 16 [1,2,10,0,7,9,8,14,4,15,5,6] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step404003 : Forces 13 101 15 [1,2,10,0,7,9,8,14,4,0,5,6] [] Required := by
  refine splitGap ?_ step432222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404004 : Forces 13 101 15 [1,2,10,0,7,9,8,0,4,14,5,6] [] Required := by
  refine priced 10002 [(1429,p 0x4c841c58841842082102),(2857,p 0x94202108)] ?_
  decide +kernel

theorem step349143 : Forces 13 101 14 [1,2,10,0,7,9,8,0,4,0,5,6] [] Required := by
  refine splitGap ?_ step404001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404003⟩, True.intro⟩, step404004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253268 : Forces 13 101 13 [1,2,10,0,7,9,8,0,4,0,5,6] [] Required := by
  refine advance 0 3 ?_ step349143
  decide +kernel

theorem step165915 : Forces 13 101 12 [1,2,10,0,7,9,8,0,4,0,5,6] [] Required := by
  refine advance 1 3 ?_ step253268
  decide +kernel

theorem step100831 : Forces 13 101 11 [1,2,10,0,7,9,8,0,4,0,5,6] [] Required := by
  refine advance 10 12 ?_ step165915
  decide +kernel

theorem step100832 : Forces 13 101 11 [1,2,0,10,7,9,8,0,4,0,5,6] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step100833 : Forces 13 101 11 [1,2,0,0,7,9,8,10,4,0,5,6] [] Required := by
  refine priced 10004 [(333,p 0xc98a48c520628e314614a29134618830c2),(334,p 0x64c52462902d4714a31134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step100834 : Forces 13 101 11 [1,2,0,0,7,9,8,0,4,10,5,6] [] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step50180 : Forces 13 101 10 [1,2,0,0,7,9,8,0,4,0,5,6] [] Required := by
  refine splitGap ?_ step100830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100831⟩, step100832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100833⟩, True.intro⟩, step100834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50181 : Forces 13 101 10 [1,2,0,0,7,0,8,9,4,0,5,6] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step50182 : Forces 13 101 10 [1,2,0,0,7,0,8,0,4,9,5,6] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step22253 : Forces 13 101 9 [1,2,0,0,7,0,8,0,4,0,5,6] [] Required := by
  refine splitGap ?_ step50177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50178⟩, step50179⟩, True.intro⟩, step50180⟩, True.intro⟩, step50181⟩, True.intro⟩, step50182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22254 : Forces 13 101 9 [1,2,0,0,7,0,0,8,4,0,5,6] [] Required := by
  refine priced 10000 [(270,p 0x32629231482a992628f34618830c2),(451,p 0x32629231482a992628d2c518828c2),(270,p 0x32629231482a990628d2c518828c2),(90,p 0xa52879a318a1c318818c2)] ?_
  decide +kernel

theorem step22255 : Forces 13 101 9 [1,2,0,0,7,0,0,0,4,8,5,6] [] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step10432 : Forces 13 101 8 [1,2,0,0,7,0,0,0,4,0,5,6] [] Required := by
  refine splitGap ?_ step22249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22250⟩, step22251⟩, True.intro⟩, step22252⟩, step22253⟩, step22254⟩, True.intro⟩, step22255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22256 : Forces 13 101 9 [1,2,0,0,0,7,0,0,4,0,5,6] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22257 : Forces 13 101 9 [1,2,8,0,0,7,0,0,4,0,5,6] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step22258 : Forces 13 101 9 [1,2,0,8,0,7,0,0,4,0,5,6] [] Required := by
  refine priced 10002 [(417,p 0x32629265524e622394834618830c2),(416,p 0x32629255324e61e394824418820c2),(417,p 0x32629255320e61e314824418820c2)] ?_
  decide +kernel

theorem step50183 : Forces 13 101 10 [1,2,0,0,8,7,0,0,4,0,5,6] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step50184 : Forces 13 101 10 [1,2,9,0,8,7,0,0,4,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50185 : Forces 13 101 10 [1,2,0,9,8,7,0,0,4,0,5,6] [] Required := by
  refine priced 10002 [(185,p 0x19314932a94730939441c834618830c2),(371,p 0x19314932a92730839439c834618830c2),(555,p 0x1931492a990730739439c824418820c2)] ?_
  decide +kernel

theorem step100835 : Forces 13 101 11 [1,2,0,0,8,7,9,0,4,0,5,6] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100836 : Forces 13 101 11 [1,2,10,0,8,7,9,0,4,0,5,6] [] Required := by
  refine priced 10000 [(513,p 0xc98a499290712830941478c41862083102),(256,p 0x64c524a92838941868a41852082902),(1026,p 0xb94a4894202108)] ?_
  decide +kernel

theorem step100837 : Forces 13 101 11 [1,2,0,10,8,7,9,0,4,0,5,6] [] Required := by
  refine priced 10001 [(435,p 0x64c524c9483894184a0a34618828c2),(217,p 0x32629254941c4a0c2c518820c2),(218,p 0x32629254941c4a0c24418820c2),(434,p 0x193149264a0e24418818c2)] ?_
  decide +kernel

theorem step100838 : Forces 13 101 11 [1,2,0,0,8,7,9,10,4,0,5,6] [] Required := by
  refine priced 10004 [(333,p 0xc98a48c520628e314614a29134618830c2),(334,p 0x64c52462902d4714a31134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step100839 : Forces 13 101 11 [1,2,0,0,8,7,9,0,4,10,5,6] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step50186 : Forces 13 101 10 [1,2,0,0,8,7,9,0,4,0,5,6] [] Required := by
  refine splitGap ?_ step100835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100836⟩, step100837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100838⟩, True.intro⟩, step100839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50187 : Forces 13 101 10 [1,2,0,0,8,7,0,9,4,0,5,6] [] Required := by
  refine priced 10001 [(241,p 0x19314918a41724e612729134618830c2),(723,p 0x19314918a41524e610728d2c518828c2),(120,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step50188 : Forces 13 101 10 [1,2,0,0,8,7,0,0,4,9,5,6] [] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step22259 : Forces 13 101 9 [1,2,0,0,8,7,0,0,4,0,5,6] [] Required := by
  refine splitGap ?_ step50183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50184⟩, step50185⟩, True.intro⟩, True.intro⟩, step50186⟩, step50187⟩, True.intro⟩, step50188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50189 : Forces 13 101 10 [1,2,0,0,0,7,8,0,4,0,5,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step50190 : Forces 13 101 10 [1,2,9,0,0,7,8,0,4,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50191 : Forces 13 101 10 [1,2,0,9,0,7,8,0,4,0,5,6] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step100840 : Forces 13 101 11 [1,2,0,0,9,7,8,0,4,0,5,6] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100841 : Forces 13 101 11 [1,2,10,0,9,7,8,0,4,0,5,6] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step100842 : Forces 13 101 11 [1,2,0,10,9,7,8,0,4,0,5,6] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step100843 : Forces 13 101 11 [1,2,0,0,9,7,8,10,4,0,5,6] [] Required := by
  refine priced 10004 [(333,p 0xc98a48c520628e314614a29134618830c2),(334,p 0x64c52462902d4714a31134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step100844 : Forces 13 101 11 [1,2,0,0,9,7,8,0,4,10,5,6] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step50192 : Forces 13 101 10 [1,2,0,0,9,7,8,0,4,0,5,6] [] Required := by
  refine splitGap ?_ step100840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100841⟩, step100842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100843⟩, True.intro⟩, step100844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50193 : Forces 13 101 10 [1,2,0,0,0,7,8,9,4,0,5,6] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step50194 : Forces 13 101 10 [1,2,0,0,0,7,8,0,4,9,5,6] [] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step22260 : Forces 13 101 9 [1,2,0,0,0,7,8,0,4,0,5,6] [] Required := by
  refine splitGap ?_ step50189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50190⟩, step50191⟩, step50192⟩, True.intro⟩, True.intro⟩, step50193⟩, True.intro⟩, step50194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22261 : Forces 13 101 9 [1,2,0,0,0,7,0,8,4,0,5,6] [] Required := by
  refine priced 10001 [(133,p 0x32629231482e51cc4d134618830c2),(534,p 0x32629231482a49cc44d2c518828c2),(266,p 0x3262922d482649cc44d2c518828c2),(134,p 0x325a9229482649cc3cd24418820c2),(133,p 0xa52841ce2c91c318818c2)] ?_
  decide +kernel

theorem step22262 : Forces 13 101 9 [1,2,0,0,0,7,0,0,4,8,5,6] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10433 : Forces 13 101 8 [1,2,0,0,0,7,0,0,4,0,5,6] [] Required := by
  refine splitGap ?_ step22256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22257⟩, step22258⟩, step22259⟩, True.intro⟩, step22260⟩, step22261⟩, True.intro⟩, step22262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22263 : Forces 13 101 9 [1,2,0,0,0,0,7,0,4,0,5,6] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step22264 : Forces 13 101 9 [1,2,8,0,0,0,7,0,4,0,5,6] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step22265 : Forces 13 101 9 [1,2,0,8,0,0,7,0,4,0,5,6] [] Required := by
  refine priced 16 [(1,p 0x3262925ca41c99e39482c518828c2),(1,p 0x32629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step50195 : Forces 13 101 10 [1,2,0,0,8,0,7,0,4,0,5,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step50196 : Forces 13 101 10 [1,2,9,0,8,0,7,0,4,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50197 : Forces 13 101 10 [1,2,0,9,8,0,7,0,4,0,5,6] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step100845 : Forces 13 101 11 [1,2,0,0,8,9,7,0,4,0,5,6] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step404005 : Forces 13 101 15 [1,2,10,0,8,9,7,0,4,0,5,6] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404006 : Forces 13 101 15 [1,2,10,14,8,9,7,0,4,0,5,6] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step432225 : Forces 13 101 16 [1,2,10,0,8,9,7,14,4,0,5,6] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432226 : Forces 13 101 16 [1,2,10,15,8,9,7,14,4,0,5,6] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step432227 : Forces 13 101 16 [1,2,10,0,8,9,7,14,4,15,5,6] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step404007 : Forces 13 101 15 [1,2,10,0,8,9,7,14,4,0,5,6] [] Required := by
  refine splitGap ?_ step432225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404008 : Forces 13 101 15 [1,2,10,0,8,9,7,0,4,14,5,6] [] Required := by
  refine priced 10002 [(1429,p 0x4c841c58841842082102),(2857,p 0x94202108)] ?_
  decide +kernel

theorem step349144 : Forces 13 101 14 [1,2,10,0,8,9,7,0,4,0,5,6] [] Required := by
  refine splitGap ?_ step404005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404007⟩, True.intro⟩, step404008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253269 : Forces 13 101 13 [1,2,10,0,8,9,7,0,4,0,5,6] [] Required := by
  refine advance 0 3 ?_ step349144
  decide +kernel

theorem step165916 : Forces 13 101 12 [1,2,10,0,8,9,7,0,4,0,5,6] [] Required := by
  refine advance 1 3 ?_ step253269
  decide +kernel

theorem step100846 : Forces 13 101 11 [1,2,10,0,8,9,7,0,4,0,5,6] [] Required := by
  refine advance 10 12 ?_ step165916
  decide +kernel

theorem step100847 : Forces 13 101 11 [1,2,0,10,8,9,7,0,4,0,5,6] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step100848 : Forces 13 101 11 [1,2,0,0,8,9,7,10,4,0,5,6] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step100849 : Forces 13 101 11 [1,2,0,0,8,9,7,0,4,10,5,6] [] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step50198 : Forces 13 101 10 [1,2,0,0,8,9,7,0,4,0,5,6] [] Required := by
  refine splitGap ?_ step100845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100846⟩, step100847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100848⟩, True.intro⟩, step100849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50199 : Forces 13 101 10 [1,2,0,0,8,0,7,9,4,0,5,6] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step50200 : Forces 13 101 10 [1,2,0,0,8,0,7,0,4,9,5,6] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step22266 : Forces 13 101 9 [1,2,0,0,8,0,7,0,4,0,5,6] [] Required := by
  refine splitGap ?_ step50195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50196⟩, step50197⟩, True.intro⟩, step50198⟩, True.intro⟩, step50199⟩, True.intro⟩, step50200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50201 : Forces 13 101 10 [1,2,0,0,0,8,7,0,4,0,5,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step50202 : Forces 13 101 10 [1,2,9,0,0,8,7,0,4,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50203 : Forces 13 101 10 [1,2,0,9,0,8,7,0,4,0,5,6] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step100850 : Forces 13 101 11 [1,2,0,0,9,8,7,0,4,0,5,6] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step404009 : Forces 13 101 15 [1,2,10,0,9,8,7,0,4,0,5,6] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404010 : Forces 13 101 15 [1,2,10,14,9,8,7,0,4,0,5,6] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step404011 : Forces 13 101 15 [1,2,10,0,9,8,7,14,4,0,5,6] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step404012 : Forces 13 101 15 [1,2,10,0,9,8,7,0,4,14,5,6] [] Required := by
  refine priced 10002 [(1429,p 0x4c841c58841842082102),(2857,p 0x94202108)] ?_
  decide +kernel

theorem step349145 : Forces 13 101 14 [1,2,10,0,9,8,7,0,4,0,5,6] [] Required := by
  refine splitGap ?_ step404009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404011⟩, True.intro⟩, step404012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253270 : Forces 13 101 13 [1,2,10,0,9,8,7,0,4,0,5,6] [] Required := by
  refine advance 0 3 ?_ step349145
  decide +kernel

theorem step165917 : Forces 13 101 12 [1,2,10,0,9,8,7,0,4,0,5,6] [] Required := by
  refine advance 1 3 ?_ step253270
  decide +kernel

theorem step100851 : Forces 13 101 11 [1,2,10,0,9,8,7,0,4,0,5,6] [] Required := by
  refine advance 10 12 ?_ step165917
  decide +kernel

theorem step100852 : Forces 13 101 11 [1,2,0,10,9,8,7,0,4,0,5,6] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step100853 : Forces 13 101 11 [1,2,0,0,9,8,7,10,4,0,5,6] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step100854 : Forces 13 101 11 [1,2,0,0,9,8,7,0,4,10,5,6] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step50204 : Forces 13 101 10 [1,2,0,0,9,8,7,0,4,0,5,6] [] Required := by
  refine splitGap ?_ step100850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100851⟩, step100852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100853⟩, True.intro⟩, step100854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50205 : Forces 13 101 10 [1,2,0,0,0,8,7,9,4,0,5,6] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step50206 : Forces 13 101 10 [1,2,0,0,0,8,7,0,4,9,5,6] [] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step22267 : Forces 13 101 9 [1,2,0,0,0,8,7,0,4,0,5,6] [] Required := by
  refine splitGap ?_ step50201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50202⟩, step50203⟩, step50204⟩, True.intro⟩, True.intro⟩, step50205⟩, True.intro⟩, step50206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22268 : Forces 13 101 9 [1,2,0,0,0,0,7,8,4,0,5,6] [] Required := by
  refine priced 9999 [(625,p 0x326292314816a3934d12c518828c2),(208,p 0x326292314816a3933cd2c518828c2),(834,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step22269 : Forces 13 101 9 [1,2,0,0,0,0,7,0,4,8,5,6] [] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step10434 : Forces 13 101 8 [1,2,0,0,0,0,7,0,4,0,5,6] [] Required := by
  refine splitGap ?_ step22263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22264⟩, step22265⟩, step22266⟩, step22267⟩, True.intro⟩, step22268⟩, True.intro⟩, step22269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10435 : Forces 13 101 8 [1,2,0,0,0,0,0,7,4,0,5,6] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step10436 : Forces 13 101 8 [1,2,0,0,0,0,0,0,4,7,5,6] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step4175 : Forces 13 101 7 [1,2,0,0,0,0,0,0,4,0,5,6] [] Required := by
  refine splitGap ?_ step10429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10430⟩, step10431⟩, step10432⟩, step10433⟩, step10434⟩, step10435⟩, True.intro⟩, step10436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1480 : Forces 13 101 6 [1,2,0,0,0,0,0,0,4,0,5,0] [] Required := by
  refine splitGap ?_ step4167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4168⟩, step4169⟩, step4170⟩, step4171⟩, step4172⟩, step4173⟩, True.intro⟩, step4174⟩, True.intro⟩, step4175⟩
  decide +kernel

theorem step4176 : Forces 13 101 7 [1,2,0,0,0,0,0,0,4,0,0,5] [6] Required := by
  refine priced 18 [(1,p 0x32c98a4994d344f2c518828c2),(1,p 0x32c98a4934d13cd24418820c2),(1,p 0xc98a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step4177 : Forces 13 101 7 [1,2,6,0,0,0,0,0,4,0,0,5] [] Required := by
  refine priced 10004 [(231,p 0x1964c524baa9a678c41862083102),(154,p 0x1964c524ba699e68a41852082902),(923,p 0x1964c524aa689e58a41842082102),(77,p 0x195ca52499e69a2108),(538,p 0x316b2279a294a),(231,p 0xc5ac79a294a)] ?_
  decide +kernel

theorem step4178 : Forces 13 101 7 [1,2,0,6,0,0,0,0,4,0,0,5] [] Required := by
  refine priced 50 [(1,p 0x1964c524caa99e394834518828c2),(1,p 0x1964c524ba699e394834518828c2),(1,p 0x1964c524ba699e39482c518828c2),(3,p 0x1964c524ba699e39482c418820c2)] ?_
  decide +kernel

end Pure13L101
