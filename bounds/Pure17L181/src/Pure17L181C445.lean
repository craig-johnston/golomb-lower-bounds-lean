import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21184 : Forces 17 181 12 [1,3,9,0,0,0,6,10,0,0,8,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x21861418b36c98940b49caa678c41862083102),(4,p 0x21861418b36c96940b49caa278c41862083102),(12,p 0x21861398b36c96940a49c9a278c41852082902),(8,p 0x2185b318b32b94940949c89e58841842082102),(4,p 0x42db263165ca4a479a2108),(2,p 0x10b663185494a46962108)] ?_
  decide +kernel

theorem step21185 : Forces 17 181 12 [1,3,9,11,0,0,6,10,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 9999 [(238,p 0x10c309cc59b64b4a05a4e4d11ca40c51862883142),(476,p 0x10c309cc59b64b4a0524e4d11ca40c51852882942),(238,p 0x216db318b2ea92940949c89a2948),(238,p 0x216db318b2ea92940949c8962948),(239,p 0x10b6c98c59729291e294a),(238,p 0x42d98c61525291a294a)] ?_
  decide +kernel

theorem step21186 : Forces 17 181 12 [1,3,9,0,11,0,6,10,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0x10c30a0c59d6cc4a0624e54931488e41872083902),(238,p 0x10c2e9ac5995ca4a0524e44831458a41852082902),(476,p 0x10c2e9ac5995ca4a04a4e44831458a41852082902),(238,p 0x216d9318b2e99294073182108),(953,p 0xeb663185494a4318c),(238,p 0x75b318c2a4a52)] ?_
  decide +kernel

theorem step21187 : Forces 17 181 12 [1,3,9,0,0,11,6,10,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(442,p 0x10c30a0c59d6cc4a0624e2d262688e41872083902),(221,p 0x8616cd62ccae525025272258841842082102),(110,p 0x42db663165d325281648841842082102),(111,p 0x10b6c98c5952529162108),(718,p 0x42d98c6152529162108),(111,p 0xeb663185494a42108)] ?_
  decide +kernel

theorem step21188 : Forces 17 181 12 [1,3,9,0,0,0,6,10,11,0,8,0,0,0,5,2] [] Required := by
  refine priced 9999 [(67,p 0x10c30a0c59b354918a40c51cba688e41872083902),(134,p 0x10c30a0c59b314918a40b51caa678c41862083102),(604,p 0x10c309ac599314916a40b51c9a268a41852082902),(202,p 0x8616cd62cb96a48a52099e58841842082102),(134,p 0x10b6c98c58a5287962108),(537,p 0x1d6cc6306962108)] ?_
  decide +kernel

theorem step21189 : Forces 17 181 12 [1,3,9,0,0,0,6,10,0,11,8,0,0,0,5,2] [] Required := by
  refine priced 9999 [(169,p 0x10c30a0c590628d98940c49cba688e41872083902),(338,p 0x10c309cc58d628c96940b49c9a278a41852082902),(56,p 0x10c2f9ac58d628b96940a49c8a268a41852082902),(113,p 0x10c2e9ac58d628b96940a49c8a268a41852082902),(56,p 0x10c2e9ac58d628b94940a49c89e58a41852082902),(113,p 0x10c2d9ac58c628b94940a49c89e58a41852082902),(28,p 0x42d98c6094a47962108),(817,p 0x3ed98c6094a47962108),(28,p 0x3ed98c6094a46962108)] ?_
  decide +kernel

theorem step21190 : Forces 17 181 12 [1,3,9,0,0,0,6,10,0,0,8,11,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x3a6b5a5494a46962108)] ?_
  decide +kernel

theorem step21191 : Forces 17 181 12 [1,3,9,0,0,0,6,10,0,0,8,0,11,0,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0e6a1418b3ad98940b49caa688e41872083902),(244,p 0x10a0e6a1398b36b96940a49c9a268a41852082902),(610,p 0x10a0e69b358b32b94940949c89e58841842082102),(122,p 0x10a0e69b358b32a92940949c89e58841842082102),(487,p 0x294a)] ?_
  decide +kernel

theorem step21192 : Forces 17 181 12 [1,3,9,0,0,0,6,10,0,0,8,0,0,11,5,2] [] Required := by
  refine collision 6 8 13 15 16 ?_
  decide +kernel

theorem step8767 : Forces 17 181 11 [1,3,9,0,0,0,6,10,0,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step21184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21185⟩, step21186⟩, step21187⟩, True.intro⟩, True.intro⟩, step21188⟩, step21189⟩, True.intro⟩, step21190⟩, step21191⟩, step21192⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
