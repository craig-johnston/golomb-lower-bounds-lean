import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4999 : Forces 13 101 7 [1,0,5,0,2,0,0,4,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19659312826990628f1483162882),(1,p 0x1965925282688e628d1083122082),(1,p 0x6594c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step5000 : Forces 13 101 7 [1,6,5,0,2,0,0,4,0,0,0,3] [] Required := by
  refine priced 10000 [(690,p 0xcb2c98941544831468c41852082902),(344,p 0xcb2b94941344831468a41852082902),(1035,p 0x195494a489a318a),(690,p 0x5ad6)] ?_
  decide +kernel

theorem step5001 : Forces 13 101 7 [1,0,5,6,2,0,0,4,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x65964c4a09a6418a1cc4162882),(1,p 0x6596494a09a2398a18c4122082),(1,p 0x32ca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step5002 : Forces 13 101 7 [1,0,5,0,2,6,0,4,0,0,0,3] [] Required := by
  refine priced 10000 [(789,p 0xcb2c98941324e610728d1883162882),(132,p 0xcb2a92941120e610728b14830e1882),(526,p 0xcb2a92941120e60e728b10830e1882),(132,p 0xcaa4a521ce70e1882),(132,p 0x3252941ce70e1882)] ?_
  decide +kernel

theorem step5003 : Forces 13 101 7 [1,0,5,0,2,0,6,4,0,0,0,3] [] Required := by
  refine priced 5001 [(345,p 0xcb2c96940a49c890628d1483162882),(43,p 0xcb2b94940949c890628b1483162882),(388,p 0xcb2a92940949c890628b14830e1882),(86,p 0x65525290e1882)] ?_
  decide +kernel

theorem step5004 : Forces 13 101 7 [1,0,5,0,2,0,0,4,6,0,0,3] [] Required := by
  refine priced 10002 [(1000,p 0xcb2629231482a990628d1883162882),(167,p 0x62d64d11cc50e1882)] ?_
  decide +kernel

theorem step5005 : Forces 13 101 7 [1,0,5,0,2,0,0,4,0,6,0,3] [] Required := by
  refine priced 10001 [(96,p 0xc98b51931282a992628d1883162882),(769,p 0xc98b51931282a890628d1883162882),(193,p 0xc98b515252822890628b14830e1882),(577,p 0xc98b5094a489e318a10840e1882)] ?_
  decide +kernel

theorem step11816 : Forces 13 101 8 [1,0,5,0,2,0,0,4,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step109303 : Forces 13 101 11 [1,7,5,0,2,0,0,4,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step109304 : Forces 13 101 11 [1,7,5,10,2,0,0,4,0,0,6,3] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step109305 : Forces 13 101 11 [1,7,5,0,2,10,0,4,0,0,6,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step176022 : Forces 13 101 12 [1,7,5,0,2,0,10,4,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step176023 : Forces 13 101 12 [1,7,5,11,2,0,10,4,0,0,6,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step176024 : Forces 13 101 12 [1,7,5,0,2,11,10,4,0,0,6,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step176025 : Forces 13 101 12 [1,7,5,0,2,0,10,4,11,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step176026 : Forces 13 101 12 [1,7,5,0,2,0,10,4,0,11,6,3] [] Required := by
  refine priced 2 [(1,p 0x264a503463142908)] ?_
  decide +kernel

theorem step109306 : Forces 13 101 11 [1,7,5,0,2,0,10,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step176022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176023⟩, True.intro⟩, step176024⟩, True.intro⟩, True.intro⟩, step176025⟩, step176026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109307 : Forces 13 101 11 [1,7,5,0,2,0,0,4,10,0,6,3] [] Required := by
  refine priced 20 [(1,p 0x19314918a4174c931468c41852082902),(1,p 0x19314918a4134c931468c41852082902)] ?_
  decide +kernel

theorem step109308 : Forces 13 101 11 [1,7,5,0,2,0,0,4,0,10,6,3] [] Required := by
  refine priced 10000 [(3333,p 0x264a5044d18c5162106),(1667,p 0x4c94a089a318a)] ?_
  decide +kernel

theorem step57171 : Forces 13 101 10 [1,7,5,0,2,0,0,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step109303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109304⟩, True.intro⟩, step109305⟩, step109306⟩, True.intro⟩, step109307⟩, step109308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26035 : Forces 13 101 9 [1,7,5,0,2,0,0,4,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step57171
  decide +kernel

theorem step11817 : Forces 13 101 8 [1,7,5,0,2,0,0,4,0,0,6,3] [] Required := by
  refine advance 0 2 ?_ step26035
  decide +kernel

theorem step11818 : Forces 13 101 8 [1,0,5,7,2,0,0,4,0,0,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step11819 : Forces 13 101 8 [1,0,5,0,2,7,0,4,0,0,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step26036 : Forces 13 101 9 [1,0,5,0,2,0,7,4,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step26037 : Forces 13 101 9 [1,8,5,0,2,0,7,4,0,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step26038 : Forces 13 101 9 [1,0,5,8,2,0,7,4,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step26039 : Forces 13 101 9 [1,0,5,0,2,8,7,4,0,0,6,3] [] Required := by
  refine priced 9997 [(636,p 0x1964c4a0624e25261292911c83162882),(91,p 0x6592d2812938f1883162882),(182,p 0x32992940b14830e1882),(1091,p 0x294a0a1082)] ?_
  decide +kernel

theorem step26040 : Forces 13 101 9 [1,0,5,0,2,0,7,4,8,0,6,3] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c99262911883162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step26041 : Forces 13 101 9 [1,0,5,0,2,0,7,4,0,8,6,3] [] Required := by
  refine priced 10001 [(667,p 0xc98940a49c890628f1883162882),(666,p 0xa94940949c890628b14830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step11820 : Forces 13 101 8 [1,0,5,0,2,0,7,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step26036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26037⟩, True.intro⟩, step26038⟩, True.intro⟩, step26039⟩, True.intro⟩, True.intro⟩, step26040⟩, step26041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11821 : Forces 13 101 8 [1,0,5,0,2,0,0,4,7,0,6,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step11822 : Forces 13 101 8 [1,0,5,0,2,0,0,4,0,7,6,3] [] Required := by
  refine priced 80 [(6,p 0x1931282a890628d1883162882),(1,p 0x17292822890628b14830e1882),(4,p 0x1525282288e628b14830e1882),(3,p 0x4a5244d18c50e1882)] ?_
  decide +kernel

theorem step5006 : Forces 13 101 7 [1,0,5,0,2,0,0,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step11816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11817⟩, True.intro⟩, step11818⟩, True.intro⟩, step11819⟩, step11820⟩, True.intro⟩, step11821⟩, step11822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1834 : Forces 13 101 6 [1,0,5,0,2,0,0,4,0,0,0,3] [] Required := by
  refine splitGap ?_ step4999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5000⟩, True.intro⟩, step5001⟩, True.intro⟩, step5002⟩, step5003⟩, True.intro⟩, step5004⟩, step5005⟩, step5006⟩, True.intro⟩
  decide +kernel

theorem step1835 : Forces 13 101 6 [1,0,0,5,2,0,0,4,0,0,0,3] [] Required := by
  refine priced 9998 [(329,p 0x1965931282a89062883106962882),(66,p 0x1965931282689062883105962882),(263,p 0x1965931282689062873105962882),(66,p 0x1965929282689062873105962882),(197,p 0x1965929282688e62873105962882),(197,p 0x1965925282688e62873105922082),(724,p 0x32a92948f18c60a1082)] ?_
  decide +kernel

theorem step1836 : Forces 13 101 6 [1,0,0,0,2,5,0,4,0,0,0,3] [] Required := by
  refine priced 9998 [(588,p 0x1965931282a49cc24e51e69a3082),(294,p 0x1965729282241cc20e51a58e1882),(294,p 0x1965729282241cc20e51a38e1882),(589,p 0x64a52838a1082),(196,p 0x316b0a1082),(196,p 0xc5ac1084)] ?_
  decide +kernel

theorem step1837 : Forces 13 101 6 [1,0,0,0,2,0,5,4,0,0,0,3] [] Required := by
  refine priced 9998 [(238,p 0x19659312818939324c52289e3882),(476,p 0x19659312818939324c5226962882),(1429,p 0x64a52838a1082)] ?_
  decide +kernel

theorem step1838 : Forces 13 101 6 [1,0,0,0,2,0,0,4,5,0,0,3] [] Required := by
  refine priced 10000 [(74,p 0x1964c52462905d524c52669a3082),(148,p 0x1964c524629055324c51a6962882),(297,p 0x1964c524629055320c51a5962882),(148,p 0x1964c52462904d320c51a5962882),(370,p 0x1964c52462904d320c51a5922082),(222,p 0x18b58f18c61238e1882),(371,p 0x18b58f18c61238a1082),(222,p 0xc5ac318c10840a1082)] ?_
  decide +kernel

theorem step5007 : Forces 13 101 7 [1,0,0,0,2,0,0,4,0,5,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d320c51e5962882),(1,p 0x19316a324a504d11cc51a4922082),(1,p 0x19316a264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step26042 : Forces 13 101 9 [1,6,0,0,2,0,0,4,0,5,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step57172 : Forces 13 101 10 [1,6,8,0,2,0,0,4,0,5,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step57173 : Forces 13 101 10 [1,6,8,9,2,0,0,4,0,5,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step109309 : Forces 13 101 11 [1,6,8,0,2,9,0,4,0,5,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step109310 : Forces 13 101 11 [1,6,8,10,2,9,0,4,0,5,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step109311 : Forces 13 101 11 [1,6,8,0,2,9,10,4,0,5,0,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step109312 : Forces 13 101 11 [1,6,8,0,2,9,0,4,10,5,0,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step109313 : Forces 13 101 11 [1,6,8,0,2,9,0,4,0,5,10,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step57174 : Forces 13 101 10 [1,6,8,0,2,9,0,4,0,5,0,3] [] Required := by
  refine splitGap ?_ step109309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109310⟩, True.intro⟩, True.intro⟩, step109311⟩, True.intro⟩, step109312⟩, True.intro⟩, step109313⟩, True.intro⟩
  decide +kernel

theorem step109314 : Forces 13 101 11 [1,6,8,0,2,0,9,4,0,5,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step109315 : Forces 13 101 11 [1,6,8,10,2,0,9,4,0,5,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step109316 : Forces 13 101 11 [1,6,8,0,2,10,9,4,0,5,0,3] [] Required := by
  refine priced 10001 [(185,p 0x19316a326250312714930a49489041872083902),(93,p 0x19316a326250312714930a49488c41862083102),(185,p 0x19316a3262502d2714930a49488c41862083102),(1389,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step109317 : Forces 13 101 11 [1,6,8,0,2,0,9,4,10,5,0,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step109318 : Forces 13 101 11 [1,6,8,0,2,0,9,4,0,5,10,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step57175 : Forces 13 101 10 [1,6,8,0,2,0,9,4,0,5,0,3] [] Required := by
  refine splitGap ?_ step109314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109315⟩, True.intro⟩, step109316⟩, True.intro⟩, True.intro⟩, step109317⟩, True.intro⟩, step109318⟩, True.intro⟩
  decide +kernel

theorem step57176 : Forces 13 101 10 [1,6,8,0,2,0,0,4,9,5,0,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step57177 : Forces 13 101 10 [1,6,8,0,2,0,0,4,0,5,9,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step26043 : Forces 13 101 9 [1,6,8,0,2,0,0,4,0,5,0,3] [] Required := by
  refine splitGap ?_ step57172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57173⟩, True.intro⟩, step57174⟩, step57175⟩, True.intro⟩, step57176⟩, True.intro⟩, step57177⟩, True.intro⟩
  decide +kernel

theorem step26044 : Forces 13 101 9 [1,6,0,8,2,0,0,4,0,5,0,3] [] Required := by
  refine priced 10002 [(256,p 0x64c5a8c9894154c8314418834618830c2),(513,p 0x64c5a8c98941544831441882c518828c2),(257,p 0x64c5a8c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step57178 : Forces 13 101 10 [1,6,0,0,2,8,0,4,0,5,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step57179 : Forces 13 101 10 [1,6,9,0,2,8,0,4,0,5,0,3] [] Required := by
  refine priced 10003 [(667,p 0x3262d464c4a0a92730939478c41862083102),(666,p 0x3262d45494a088e73073942908),(2000,p 0x5ad6)] ?_
  decide +kernel

theorem step57180 : Forces 13 101 10 [1,6,0,9,2,8,0,4,0,5,0,3] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a92730939439c834518828c2),(294,p 0x3262d464b4a0990730839439c82c518828c2),(294,p 0x19316a325a504c839841ca2c518828c2),(589,p 0x19316a2a4a5044739839ca1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step57181 : Forces 13 101 10 [1,6,0,0,2,8,9,4,0,5,0,3] [] Required := by
  refine priced 10004 [(417,p 0x3262d464c4a0624e2d261492913c718838c2),(83,p 0xc98b519292812938f34618830c2),(500,p 0x64c5a8a92940b1c318818c2),(417,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step57182 : Forces 13 101 10 [1,6,0,0,2,8,0,4,9,5,0,3] [] Required := by
  refine priced 10002 [(513,p 0x3262d4316918b41524e612728f34618830c2),(769,p 0x19316a16b4911ce60e728d1c318818c2),(256,p 0xc98b50f1ce60e728b1c318818c2),(257,p 0x64c5a878e730b1c318818c2)] ?_
  decide +kernel

theorem step176027 : Forces 13 101 12 [1,6,0,0,2,8,0,4,0,5,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step176028 : Forces 13 101 12 [1,6,11,0,2,8,0,4,0,5,9,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step176029 : Forces 13 101 12 [1,6,0,11,2,8,0,4,0,5,9,3] [] Required := by
  refine priced 9997 [(500,p 0x64c4a0a92730939441c834618830c2),(333,p 0x64c4a0990730839439c834618830c2),(1000,p 0x94a439ce)] ?_
  decide +kernel

theorem step176030 : Forces 13 101 12 [1,6,0,0,2,8,11,4,0,5,9,3] [] Required := by
  refine priced 10003 [(417,p 0x64c4a0524e252612929134618830c2),(833,p 0xa92940d1c318818c2),(833,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step176031 : Forces 13 101 12 [1,6,0,0,2,8,0,4,11,5,9,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step109319 : Forces 13 101 11 [1,6,0,0,2,8,0,4,0,5,9,3] [] Required := by
  refine splitGap ?_ step176027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176028⟩, step176029⟩, True.intro⟩, True.intro⟩, step176030⟩, True.intro⟩, step176031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57183 : Forces 13 101 10 [1,6,0,0,2,8,0,4,0,5,9,3] [] Required := by
  refine advance 4 6 ?_ step109319
  decide +kernel

theorem step26045 : Forces 13 101 9 [1,6,0,0,2,8,0,4,0,5,0,3] [] Required := by
  refine splitGap ?_ step57178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57179⟩, step57180⟩, True.intro⟩, True.intro⟩, step57181⟩, True.intro⟩, step57182⟩, True.intro⟩, step57183⟩, True.intro⟩
  decide +kernel

theorem step57184 : Forces 13 101 10 [1,6,0,0,2,0,8,4,0,5,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step109320 : Forces 13 101 11 [1,6,9,0,2,0,8,4,0,5,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step109321 : Forces 13 101 11 [1,6,9,10,2,0,8,4,0,5,0,3] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step109322 : Forces 13 101 11 [1,6,9,0,2,10,8,4,0,5,0,3] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step109323 : Forces 13 101 11 [1,6,9,0,2,0,8,4,10,5,0,3] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step109324 : Forces 13 101 11 [1,6,9,0,2,0,8,4,0,5,10,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step57185 : Forces 13 101 10 [1,6,9,0,2,0,8,4,0,5,0,3] [] Required := by
  refine splitGap ?_ step109320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109321⟩, True.intro⟩, step109322⟩, True.intro⟩, True.intro⟩, step109323⟩, True.intro⟩, step109324⟩, True.intro⟩
  decide +kernel

theorem step57186 : Forces 13 101 10 [1,6,0,9,2,0,8,4,0,5,0,3] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e4c8314418834518828c2),(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step57187 : Forces 13 101 10 [1,6,0,0,2,9,8,4,0,5,0,3] [] Required := by
  refine priced 10004 [(417,p 0x3262d464c4a0624e2d261492913c718838c2),(83,p 0xc98b519292812938f34618830c2),(500,p 0x64c5a8a92940b1c318818c2),(417,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step57188 : Forces 13 101 10 [1,6,0,0,2,0,8,4,9,5,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step57189 : Forces 13 101 10 [1,6,0,0,2,0,8,4,0,5,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step26046 : Forces 13 101 9 [1,6,0,0,2,0,8,4,0,5,0,3] [] Required := by
  refine splitGap ?_ step57184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57185⟩, step57186⟩, True.intro⟩, step57187⟩, True.intro⟩, True.intro⟩, step57188⟩, True.intro⟩, step57189⟩, True.intro⟩
  decide +kernel

theorem step26047 : Forces 13 101 9 [1,6,0,0,2,0,0,4,8,5,0,3] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2)] ?_
  decide +kernel

theorem step57190 : Forces 13 101 10 [1,6,0,0,2,0,0,4,0,5,8,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step57191 : Forces 13 101 10 [1,6,9,0,2,0,0,4,0,5,8,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step57192 : Forces 13 101 10 [1,6,0,9,2,0,0,4,0,5,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step57193 : Forces 13 101 10 [1,6,0,0,2,9,0,4,0,5,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57194 : Forces 13 101 10 [1,6,0,0,2,0,9,4,0,5,8,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step57195 : Forces 13 101 10 [1,6,0,0,2,0,0,4,9,5,8,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step26048 : Forces 13 101 9 [1,6,0,0,2,0,0,4,0,5,8,3] [] Required := by
  refine splitGap ?_ step57190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57191⟩, step57192⟩, True.intro⟩, step57193⟩, step57194⟩, True.intro⟩, step57195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11823 : Forces 13 101 8 [1,6,0,0,2,0,0,4,0,5,0,3] [] Required := by
  refine splitGap ?_ step26042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26043⟩, step26044⟩, True.intro⟩, step26045⟩, step26046⟩, True.intro⟩, step26047⟩, True.intro⟩, step26048⟩, True.intro⟩
  decide +kernel

theorem step5008 : Forces 13 101 7 [1,6,0,0,2,0,0,4,0,5,0,3] [] Required := by
  refine advance 0 2 ?_ step11823
  decide +kernel

theorem step5009 : Forces 13 101 7 [1,0,6,0,2,0,0,4,0,5,0,3] [] Required := by
  refine priced 10001 [(96,p 0xc98b51931282a992628d1883162882),(769,p 0xc98b51931282a890628d1883162882),(193,p 0xc98b515252822890628b14830e1882),(577,p 0xc98b5094a489e318a10840e1882)] ?_
  decide +kernel

theorem step5010 : Forces 13 101 7 [1,0,0,6,2,0,0,4,0,5,0,3] [] Required := by
  refine priced 10003 [(526,p 0xc98b51931282a99062883106962882),(527,p 0xc98b5192d282689062873105962882)] ?_
  decide +kernel

theorem step5011 : Forces 13 101 7 [1,0,0,0,2,6,0,4,0,5,0,3] [] Required := by
  refine priced 9998 [(372,p 0xc98b51931283251cc28e52269a3082),(390,p 0xc98b51931282641cc20e51a6962882),(178,p 0xc98b51525282241cc20e51a58e1882),(248,p 0xc98b50739c38a1082),(479,p 0xc5ac38a1082),(17,p 0xb5ac38a1082),(479,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step5012 : Forces 13 101 7 [1,0,0,0,2,0,6,4,0,5,0,3] [] Required := by
  refine priced 10003 [(317,p 0xc98b519312818939524c5226962882),(370,p 0xc98b519312814939120c5226962882),(70,p 0xc98b519312814939120c51a5962882),(282,p 0x64c5a8a92941120c51658e1882),(1091,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step5013 : Forces 13 101 7 [1,0,0,0,2,0,0,4,6,5,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d320c51e5962882),(1,p 0x64c5a862d24d11cc51a4922082),(1,p 0x3262d444f18c51638e1882)] ?_
  decide +kernel

theorem step11824 : Forces 13 101 8 [1,0,0,0,2,0,0,4,0,5,6,3] [7] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step109325 : Forces 13 101 11 [1,7,0,0,2,0,0,4,0,5,6,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step109326 : Forces 13 101 11 [1,7,10,0,2,0,0,4,0,5,6,3] [] Required := by
  refine priced 4 [(1,p 0xa9294113463142908),(1,p 0x1294913463142908)] ?_
  decide +kernel

theorem step109327 : Forces 13 101 11 [1,7,0,10,2,0,0,4,0,5,6,3] [] Required := by
  refine priced 20 [(1,p 0xc9894154c8314398834518828c2),(1,p 0xc98941344831439882c518828c2),(1,p 0xf34631418c6)] ?_
  decide +kernel

theorem step354051 : Forces 13 101 14 [1,7,0,0,2,10,0,4,0,5,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step433181 : Forces 13 101 16 [1,7,13,0,2,10,0,4,0,5,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step433182 : Forces 13 101 16 [1,7,13,15,2,10,0,4,0,5,6,3] [] Required := by
  refine priced 9 [(1,p 0x3262504c839841ca)] ?_
  decide +kernel

theorem step444875 : Forces 13 101 17 [1,7,13,0,2,10,15,4,0,5,6,3] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step444876 : Forces 13 101 17 [1,7,13,16,2,10,15,4,0,5,6,3] [] Required := by
  refine collision 2 4 5 8 29 ?_
  decide +kernel

theorem step444877 : Forces 13 101 17 [1,7,13,0,2,10,15,4,16,5,6,3] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step433183 : Forces 13 101 16 [1,7,13,0,2,10,15,4,0,5,6,3] [] Required := by
  refine splitGap ?_ step444875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433184 : Forces 13 101 16 [1,7,13,0,2,10,0,4,15,5,6,3] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step406415 : Forces 13 101 15 [1,7,13,0,2,10,0,4,0,5,6,3] [] Required := by
  refine splitGap ?_ step433181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433182⟩, True.intro⟩, True.intro⟩, step433183⟩, True.intro⟩, step433184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354052 : Forces 13 101 14 [1,7,13,0,2,10,0,4,0,5,6,3] [] Required := by
  refine advance 9 12 ?_ step406415
  decide +kernel

theorem step354053 : Forces 13 101 14 [1,7,0,13,2,10,0,4,0,5,6,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step354054 : Forces 13 101 14 [1,7,0,0,2,10,13,4,0,5,6,3] [] Required := by
  refine priced 9999 [(769,p 0x19312812938d2c318818c2),(3077,p 0x25291618c6),(3077,p 0x18c6)] ?_
  decide +kernel

theorem step354055 : Forces 13 101 14 [1,7,0,0,2,10,0,4,13,5,6,3] [] Required := by
  refine priced 4 [(1,p 0x890730d24318818c2)] ?_
  decide +kernel

theorem step263941 : Forces 13 101 13 [1,7,0,0,2,10,0,4,0,5,6,3] [] Required := by
  refine splitGap ?_ step354051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354052⟩, step354053⟩, True.intro⟩, True.intro⟩, step354054⟩, True.intro⟩, step354055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176032 : Forces 13 101 12 [1,7,0,0,2,10,0,4,0,5,6,3] [] Required := by
  refine advance 4 6 ?_ step263941
  decide +kernel

theorem step109328 : Forces 13 101 11 [1,7,0,0,2,10,0,4,0,5,6,3] [] Required := by
  refine advance 9 11 ?_ step176032
  decide +kernel

theorem step109329 : Forces 13 101 11 [1,7,0,0,2,0,10,4,0,5,6,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step109330 : Forces 13 101 11 [1,7,0,0,2,0,0,4,10,5,6,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step57196 : Forces 13 101 10 [1,7,0,0,2,0,0,4,0,5,6,3] [] Required := by
  refine splitGap ?_ step109325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109326⟩, step109327⟩, True.intro⟩, step109328⟩, step109329⟩, True.intro⟩, step109330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26049 : Forces 13 101 9 [1,7,0,0,2,0,0,4,0,5,6,3] [] Required := by
  refine advance 10 12 ?_ step57196
  decide +kernel

theorem step11825 : Forces 13 101 8 [1,7,0,0,2,0,0,4,0,5,6,3] [] Required := by
  refine advance 0 2 ?_ step26049
  decide +kernel

theorem step11826 : Forces 13 101 8 [1,0,7,0,2,0,0,4,0,5,6,3] [] Required := by
  refine priced 10 [(1,p 0x1931282a890628d1883162882),(1,p 0x44d18c50a1082)] ?_
  decide +kernel

theorem step11827 : Forces 13 101 8 [1,0,0,7,2,0,0,4,0,5,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step11828 : Forces 13 101 8 [1,0,0,0,2,7,0,4,0,5,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step11829 : Forces 13 101 8 [1,0,0,0,2,0,7,4,0,5,6,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step11830 : Forces 13 101 8 [1,0,0,0,2,0,0,4,7,5,6,3] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step5014 : Forces 13 101 7 [1,0,0,0,2,0,0,4,0,5,6,3] [] Required := by
  refine splitGap ?_ step11824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11825⟩, step11826⟩, step11827⟩, True.intro⟩, step11828⟩, step11829⟩, True.intro⟩, step11830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1839 : Forces 13 101 6 [1,0,0,0,2,0,0,4,0,5,0,3] [] Required := by
  refine splitGap ?_ step5007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5008⟩, step5009⟩, step5010⟩, True.intro⟩, step5011⟩, step5012⟩, True.intro⟩, step5013⟩, True.intro⟩, step5014⟩, True.intro⟩
  decide +kernel

end Pure13L101
