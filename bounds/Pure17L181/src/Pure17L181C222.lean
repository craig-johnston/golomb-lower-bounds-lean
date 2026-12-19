import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17914 : Forces 17 181 12 [1,3,0,0,6,0,8,10,0,0,9,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x21861418b36c98940b49ca92628f34618830c2),(4,p 0x21861418b36c96940b49ca90628f34618830c2),(12,p 0x21861398b36c96940a49c990628f34518828c2),(8,p 0x2185b318b32b94940949c88e628b24418820c2),(4,p 0x42db263165ca4a478c62891c318818c2),(2,p 0x42d98c61525290c63091c318818c2)] ?_
  decide +kernel

theorem step36166 : Forces 17 181 13 [1,3,11,0,6,0,8,10,0,0,9,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b64c4a05a4e54931478c41862083102),(4,p 0x10c30a0c59b64b4a05a4e54831478c41862083102),(12,p 0x10c309cc59b64b4a0524e4c831478c41852082902),(8,p 0x10c2d98c5995ca4a04a4e44731458841842082102),(4,p 0x216d9318b2e52523c63142108),(2,p 0x216cc630a9294863182108)] ?_
  decide +kernel

theorem step36167 : Forces 17 181 13 [1,3,11,12,6,0,8,10,0,0,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step36168 : Forces 17 181 13 [1,3,11,0,6,12,8,10,0,0,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step36169 : Forces 17 181 13 [1,3,11,0,6,0,8,10,12,0,9,0,0,0,5,2] [] Required := by
  refine priced 101 [(1,p 0x86185062cd9aa48c5205a8e54931478c41862083102),(3,p 0x86184e62cc98a48b5205a8e4c931478a41852082902),(3,p 0x86184e62cc98a48b520528e4c931478a41852082902),(3,p 0x8617cd62cc98a48b520528e4c831468a41852082902),(1,p 0x216d9318b2e52923c63142108),(2,p 0x3a6b5a)] ?_
  decide +kernel

theorem step36170 : Forces 17 181 13 [1,3,11,0,6,0,8,10,0,12,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(114,p 0x86185062c83146cc4a0624e5ca31488e41872083902),(172,p 0x86185062c83146cc4a0624e54a31488e41872083902),(343,p 0x8617cd62c6b145cb4a0524e44831468a41852082902),(228,p 0x86174d62c63145cb4a0524e44831468a41852082902),(457,p 0x42d98c6094a4318c)] ?_
  decide +kernel

theorem step36171 : Forces 17 181 13 [1,3,11,0,6,0,8,10,0,0,9,12,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x86141ac20d59b64c4a05a4e4c931478c41862083102),(1,p 0xe7385294)] ?_
  decide +kernel

theorem step36172 : Forces 17 181 13 [1,3,11,0,6,0,8,10,0,0,9,0,12,0,5,2] [] Required := by
  refine priced 10000 [(32,p 0x8507350a0c5a16cc4a05a4e5ca31489041872083902),(49,p 0x8507350a0c59b64b4a05a4e54931488e41862083102),(163,p 0x8507350a0c59b64b4a05a4e54931478c41862083102),(714,p 0x85073509ac59b5cb4a0524e4c831468a41852082902),(16,p 0x850734e9ac5995cb4a0524e44831468a41852082902),(146,p 0x41ce18c61725291e318a)] ?_
  decide +kernel

theorem step36173 : Forces 17 181 13 [1,3,11,0,6,0,8,10,0,0,9,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630a9294863182108)] ?_
  decide +kernel

theorem step17915 : Forces 17 181 12 [1,3,11,0,6,0,8,10,0,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step36166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36167⟩, True.intro⟩, step36168⟩, True.intro⟩, True.intro⟩, step36169⟩, step36170⟩, True.intro⟩, step36171⟩, step36172⟩, step36173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17916 : Forces 17 181 12 [1,3,0,11,6,0,8,10,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 10001 [(33,p 0x10c30a0c59d6cc4a0624e5ca314498844818840c2),(164,p 0x10c309cc59b64b4a05a4e4c8314398834518828c2),(624,p 0x10c309cc59b64b4a0524e4c8314398834518828c2),(164,p 0x10c2d98c5995cb4a0524e44831439882c518828c2),(17,p 0x10b663185494a4318c1c318818c2)] ?_
  decide +kernel

theorem step17917 : Forces 17 181 12 [1,3,0,0,6,11,8,10,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 10007 [(77,p 0x10c30a0c59d6cc4a05a4e2d2616929344818840c2),(383,p 0x10c30a0c59b64c4a05a4e292612928f34618830c2),(230,p 0x86185062cdb25a502d2714930f34618830c2),(421,p 0x216cc630b9294891c318818c2)] ?_
  decide +kernel

theorem step17918 : Forces 17 181 12 [1,3,0,0,6,0,8,10,11,0,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(180,p 0x10c30a0c59b354918a40b51ca92629134618830c2),(180,p 0x10c30a0c59b314918a40b51ca92628f34618830c2),(181,p 0x10c30a0c59b314916a40b51c992628d2c518828c2),(360,p 0x10c2e9ac5992d4916a40a51c990628d2c518828c2),(270,p 0x10b66318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step36174 : Forces 17 181 13 [1,3,0,0,6,0,8,10,0,11,9,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98940b49ca92628f34618830c2),(4,p 0x10c30a0c58d628c96940b49ca90628f34618830c2),(12,p 0x10c309cc58d628c96940a49c990628f34518828c2),(8,p 0x10c2d98c58c628b94940949c88e628b24418820c2),(4,p 0x10b6c98c58a4a478c62891c318818c2),(2,p 0x10b6631825290c63091c318818c2)] ?_
  decide +kernel

theorem step36175 : Forces 17 181 13 [1,3,12,0,6,0,8,10,0,11,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(114,p 0x86185062c83146cc4a0624e5ca31488e41872083902),(172,p 0x86185062c83146cc4a0624e54a31488e41872083902),(343,p 0x8617cd62c6b145cb4a0524e44831468a41852082902),(228,p 0x86174d62c63145cb4a0524e44831468a41852082902),(457,p 0x42d98c6094a4318c)] ?_
  decide +kernel

theorem step36176 : Forces 17 181 13 [1,3,0,12,6,0,8,10,0,11,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step36177 : Forces 17 181 13 [1,3,0,0,6,12,8,10,0,11,9,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step36178 : Forces 17 181 13 [1,3,0,0,6,0,8,10,12,11,9,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430c28316358a18c48c620a92628f34618830c2),(4,p 0x21861418b1ac50c624a90628f34618830c2),(12,p 0x21861398b1ac50c624990628f34518828c2),(8,p 0x10c2d98c58c62888e628b24418820c2),(4,p 0x85b64c62c78c62891c318818c2),(2,p 0x85b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step36179 : Forces 17 181 13 [1,3,0,0,6,0,8,10,0,11,9,12,0,0,5,2] [] Required := by
  refine priced 84 [(3,p 0x86141ac20d5906a8d98940c49ca9462913c718838c2),(2,p 0x86141ac1cd58d6a8c96940b49c890628f2c518828c2),(1,p 0x4309cd60d6acc96940a49c890628d2c518828c2),(4,p 0x426b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step36180 : Forces 17 181 13 [1,3,0,0,6,0,8,10,0,11,9,0,12,0,5,2] [] Required := by
  refine priced 10004 [(201,p 0x8507350a0c590628d98940b49cb9462913c718838c2),(33,p 0x85073509ac58d628b96940a49c990628f34518828c2),(652,p 0x85073509ac58d628b96940a49c990628d2c518828c2),(34,p 0x850734d9ac58c628b96940a49c890628d2c518828c2),(50,p 0x85073463185494a078e62891c318818c2),(318,p 0xe73818c6)] ?_
  decide +kernel

theorem step59251 : Forces 17 181 14 [1,3,0,0,6,0,8,10,0,11,9,0,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step59252 : Forces 17 181 14 [1,3,13,0,6,0,8,10,0,11,9,0,0,12,5,2] [] Required := by
  refine collision 0 3 13 15 17 ?_
  decide +kernel

theorem step59253 : Forces 17 181 14 [1,3,0,13,6,0,8,10,0,11,9,0,0,12,5,2] [] Required := by
  refine collision 3 5 13 16 19 ?_
  decide +kernel

theorem step59254 : Forces 17 181 14 [1,3,0,0,6,13,8,10,0,11,9,0,0,12,5,2] [] Required := by
  refine collision 4 6 13 16 19 ?_
  decide +kernel

theorem step59255 : Forces 17 181 14 [1,3,0,0,6,0,8,10,13,11,9,0,0,12,5,2] [] Required := by
  refine priced 10003 [(513,p 0x861398b1ac50c624a92628f2c518828c2),(513,p 0x85f358b18c50c624990628d2c518828c2),(256,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step59256 : Forces 17 181 14 [1,3,0,0,6,0,8,10,0,11,9,13,0,12,5,2] [] Required := by
  refine priced 9999 [(230,p 0x2141ac20d5906a8d98940c49cb9462913c718838c2),(153,p 0x2141ac1cd58d6a8c96940b49c990628f34518828c2),(77,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(153,p 0x2141ac1cd58d6a8c96940a49c990628f2c518828c2),(153,p 0x10a0d60d6acc96940a49c890628f2c518828c2),(498,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step59257 : Forces 17 181 14 [1,3,0,0,6,0,8,10,0,11,9,0,13,12,5,2] [] Required := by
  refine priced 9999 [(952,p 0x109cc58d628b96940b49c990628f2c518828c2),(477,p 0x18c6094a478c62891c318818c2)] ?_
  decide +kernel

theorem step36181 : Forces 17 181 13 [1,3,0,0,6,0,8,10,0,11,9,0,0,12,5,2] [] Required := by
  refine splitGap ?_ step59251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59252⟩, step59253⟩, True.intro⟩, step59254⟩, True.intro⟩, True.intro⟩, step59255⟩, True.intro⟩, True.intro⟩, step59256⟩, step59257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17919 : Forces 17 181 12 [1,3,0,0,6,0,8,10,0,11,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step36174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36175⟩, step36176⟩, True.intro⟩, step36177⟩, True.intro⟩, True.intro⟩, step36178⟩, True.intro⟩, True.intro⟩, step36179⟩, step36180⟩, step36181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17920 : Forces 17 181 12 [1,3,0,0,6,0,8,10,0,0,9,11,0,0,5,2] [] Required := by
  refine priced 68 [(1,p 0x10c2835841ab42d98940c49ca9462913c718838c2),(2,p 0x10c2835841ab36c98940b49c992629134618830c2),(2,p 0x10c2835839ab36c96940b49c990628f2c518828c2),(3,p 0x109ad69525290c63091c318818c2)] ?_
  decide +kernel

theorem step17921 : Forces 17 181 12 [1,3,0,0,6,0,8,10,0,0,9,0,11,0,5,2] [] Required := by
  refine priced 9998 [(43,p 0x10a0e6a1418b42d98940b49cb94629144718838c2),(131,p 0x10a0e6a13d8b36c96940b49c992628f34518828c2),(217,p 0x10a0e6a1398b36b96940b49c992628f34518828c2),(131,p 0x10a0e6a1398b36b96940b49c992628f2c518828c2),(391,p 0x10a0e6a1398b36b96940a49c990628f2c518828c2),(87,p 0x10a0e69b318b2ea92940949c88e628b1c318818c2),(478,p 0xa52818c6)] ?_
  decide +kernel

theorem step17922 : Forces 17 181 12 [1,3,0,0,6,0,8,10,0,0,9,0,0,11,5,2] [] Required := by
  refine collision 6 8 13 16 18 ?_
  decide +kernel

theorem step7487 : Forces 17 181 11 [1,3,0,0,6,0,8,10,0,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step17914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17915⟩, step17916⟩, True.intro⟩, step17917⟩, True.intro⟩, True.intro⟩, step17918⟩, step17919⟩, True.intro⟩, step17920⟩, step17921⟩, step17922⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
