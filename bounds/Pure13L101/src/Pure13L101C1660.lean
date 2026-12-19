import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42908 : Forces 13 101 9 [1,0,0,0,6,0,4,0,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step151750 : Forces 13 101 11 [1,8,0,0,6,0,4,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step231752 : Forces 13 101 12 [1,8,10,0,6,0,4,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step326254 : Forces 13 101 13 [1,8,10,11,6,0,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326255 : Forces 13 101 13 [1,8,10,11,6,12,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step326256 : Forces 13 101 13 [1,8,10,11,6,0,4,12,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step326257 : Forces 13 101 13 [1,8,10,11,6,0,4,0,7,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step231753 : Forces 13 101 12 [1,8,10,11,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step326254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326255⟩, True.intro⟩, step326256⟩, True.intro⟩, step326257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326258 : Forces 13 101 13 [1,8,10,0,6,11,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step326259 : Forces 13 101 13 [1,8,10,12,6,11,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step326260 : Forces 13 101 13 [1,8,10,0,6,11,4,12,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step326261 : Forces 13 101 13 [1,8,10,0,6,11,4,0,7,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step231754 : Forces 13 101 12 [1,8,10,0,6,11,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step326258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326260⟩, True.intro⟩, step326261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231755 : Forces 13 101 12 [1,8,10,0,6,0,4,11,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step231756 : Forces 13 101 12 [1,8,10,0,6,0,4,0,7,11,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step151751 : Forces 13 101 11 [1,8,10,0,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step231752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231753⟩, True.intro⟩, step231754⟩, True.intro⟩, step231755⟩, True.intro⟩, step231756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231757 : Forces 13 101 12 [1,8,0,10,6,0,4,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step326262 : Forces 13 101 13 [1,8,11,10,6,0,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326263 : Forces 13 101 13 [1,8,11,10,6,12,4,0,7,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step326264 : Forces 13 101 13 [1,8,11,10,6,0,4,12,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step326265 : Forces 13 101 13 [1,8,11,10,6,0,4,0,7,12,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step231758 : Forces 13 101 12 [1,8,11,10,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step326262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326263⟩, True.intro⟩, step326264⟩, True.intro⟩, step326265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326266 : Forces 13 101 13 [1,8,0,10,6,11,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326267 : Forces 13 101 13 [1,8,12,10,6,11,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step326268 : Forces 13 101 13 [1,8,0,10,6,11,4,12,7,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step326269 : Forces 13 101 13 [1,8,0,10,6,11,4,0,7,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step231759 : Forces 13 101 12 [1,8,0,10,6,11,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step326266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326268⟩, True.intro⟩, step326269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326270 : Forces 13 101 13 [1,8,0,10,6,0,4,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step326271 : Forces 13 101 13 [1,8,12,10,6,0,4,11,7,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step326272 : Forces 13 101 13 [1,8,0,10,6,12,4,11,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step326273 : Forces 13 101 13 [1,8,0,10,6,0,4,11,7,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231760 : Forces 13 101 12 [1,8,0,10,6,0,4,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step326270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326271⟩, True.intro⟩, True.intro⟩, step326272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231761 : Forces 13 101 12 [1,8,0,10,6,0,4,0,7,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step151752 : Forces 13 101 11 [1,8,0,10,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step231757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231758⟩, True.intro⟩, True.intro⟩, step231759⟩, True.intro⟩, step231760⟩, True.intro⟩, step231761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231762 : Forces 13 101 12 [1,8,0,0,6,10,4,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step231763 : Forces 13 101 12 [1,8,11,0,6,10,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step326274 : Forces 13 101 13 [1,8,0,11,6,10,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326275 : Forces 13 101 13 [1,8,12,11,6,10,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step326276 : Forces 13 101 13 [1,8,0,11,6,10,4,12,7,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step326277 : Forces 13 101 13 [1,8,0,11,6,10,4,0,7,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step231764 : Forces 13 101 12 [1,8,0,11,6,10,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step326274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326276⟩, True.intro⟩, step326277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326278 : Forces 13 101 13 [1,8,0,0,6,10,4,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step326279 : Forces 13 101 13 [1,8,12,0,6,10,4,11,7,0,3,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step326280 : Forces 13 101 13 [1,8,0,12,6,10,4,11,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step326281 : Forces 13 101 13 [1,8,0,0,6,10,4,11,7,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231765 : Forces 13 101 12 [1,8,0,0,6,10,4,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step326278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326279⟩, step326280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231766 : Forces 13 101 12 [1,8,0,0,6,10,4,0,7,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step151753 : Forces 13 101 11 [1,8,0,0,6,10,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step231762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231763⟩, step231764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231765⟩, True.intro⟩, step231766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231767 : Forces 13 101 12 [1,8,0,0,6,0,4,10,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step326282 : Forces 13 101 13 [1,8,11,0,6,0,4,10,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step392416 : Forces 13 101 14 [1,8,11,12,6,0,4,10,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step392417 : Forces 13 101 14 [1,8,11,12,6,13,4,10,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step392418 : Forces 13 101 14 [1,8,11,12,6,0,4,10,7,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step326283 : Forces 13 101 13 [1,8,11,12,6,0,4,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step392416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392419 : Forces 13 101 14 [1,8,11,0,6,12,4,10,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step392420 : Forces 13 101 14 [1,8,11,13,6,12,4,10,7,0,3,2] [] Required := by
  refine collision 0 4 5 9 33 ?_
  decide +kernel

theorem step392421 : Forces 13 101 14 [1,8,11,0,6,12,4,10,7,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step326284 : Forces 13 101 13 [1,8,11,0,6,12,4,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step392419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326285 : Forces 13 101 13 [1,8,11,0,6,0,4,10,7,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step231768 : Forces 13 101 12 [1,8,11,0,6,0,4,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step326282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326283⟩, True.intro⟩, step326284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231769 : Forces 13 101 12 [1,8,0,11,6,0,4,10,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step231770 : Forces 13 101 12 [1,8,0,0,6,11,4,10,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step231771 : Forces 13 101 12 [1,8,0,0,6,0,4,10,7,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151754 : Forces 13 101 11 [1,8,0,0,6,0,4,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step231767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231768⟩, step231769⟩, True.intro⟩, step231770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151755 : Forces 13 101 11 [1,8,0,0,6,0,4,0,7,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step89105 : Forces 13 101 10 [1,8,0,0,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step151750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151751⟩, step151752⟩, True.intro⟩, step151753⟩, True.intro⟩, step151754⟩, True.intro⟩, step151755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42909 : Forces 13 101 9 [1,8,0,0,6,0,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89105
  decide +kernel

theorem step89106 : Forces 13 101 10 [1,0,8,0,6,0,4,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step231772 : Forces 13 101 12 [1,9,8,0,6,0,4,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step231773 : Forces 13 101 12 [1,9,8,11,6,0,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step231774 : Forces 13 101 12 [1,9,8,0,6,11,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step231775 : Forces 13 101 12 [1,9,8,0,6,0,4,11,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step231776 : Forces 13 101 12 [1,9,8,0,6,0,4,0,7,11,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step151756 : Forces 13 101 11 [1,9,8,0,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step231772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231773⟩, True.intro⟩, step231774⟩, True.intro⟩, step231775⟩, True.intro⟩, step231776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89107 : Forces 13 101 10 [1,9,8,0,6,0,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151756
  decide +kernel

theorem step151757 : Forces 13 101 11 [1,0,8,9,6,0,4,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step326286 : Forces 13 101 13 [1,10,8,9,6,0,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326287 : Forces 13 101 13 [1,10,8,9,6,12,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step326288 : Forces 13 101 13 [1,10,8,9,6,0,4,12,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step326289 : Forces 13 101 13 [1,10,8,9,6,0,4,0,7,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step231777 : Forces 13 101 12 [1,10,8,9,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step326286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326287⟩, True.intro⟩, step326288⟩, True.intro⟩, step326289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151758 : Forces 13 101 11 [1,10,8,9,6,0,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step231777
  decide +kernel

theorem step151759 : Forces 13 101 11 [1,0,8,9,6,10,4,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step151760 : Forces 13 101 11 [1,0,8,9,6,0,4,10,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step151761 : Forces 13 101 11 [1,0,8,9,6,0,4,0,7,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step89108 : Forces 13 101 10 [1,0,8,9,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step151757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151759⟩, True.intro⟩, step151760⟩, True.intro⟩, step151761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151762 : Forces 13 101 11 [1,0,8,0,6,9,4,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step151763 : Forces 13 101 11 [1,10,8,0,6,9,4,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step151764 : Forces 13 101 11 [1,0,8,10,6,9,4,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step151765 : Forces 13 101 11 [1,0,8,0,6,9,4,10,7,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x326292314818a3911c83162882),(357,p 0xc94a48b10830e1882),(1429,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step151766 : Forces 13 101 11 [1,0,8,0,6,9,4,0,7,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step89109 : Forces 13 101 10 [1,0,8,0,6,9,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step151762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151763⟩, True.intro⟩, step151764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151765⟩, True.intro⟩, step151766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89110 : Forces 13 101 10 [1,0,8,0,6,0,4,9,7,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step89111 : Forces 13 101 10 [1,0,8,0,6,0,4,0,7,9,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step42910 : Forces 13 101 9 [1,0,8,0,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step89106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89107⟩, True.intro⟩, step89108⟩, True.intro⟩, step89109⟩, True.intro⟩, step89110⟩, True.intro⟩, step89111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89112 : Forces 13 101 10 [1,0,0,8,6,0,4,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step231778 : Forces 13 101 12 [1,9,0,8,6,0,4,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step326290 : Forces 13 101 13 [1,9,11,8,6,0,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326291 : Forces 13 101 13 [1,9,11,8,6,12,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(833,p 0x22420e)] ?_
  decide +kernel

theorem step326292 : Forces 13 101 13 [1,9,11,8,6,0,4,12,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step326293 : Forces 13 101 13 [1,9,11,8,6,0,4,0,7,12,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step231779 : Forces 13 101 12 [1,9,11,8,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step326290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326291⟩, True.intro⟩, step326292⟩, True.intro⟩, step326293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326294 : Forces 13 101 13 [1,9,0,8,6,11,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326295 : Forces 13 101 13 [1,9,12,8,6,11,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step326296 : Forces 13 101 13 [1,9,0,8,6,11,4,12,7,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c520628e3c718838c2),(500,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step326297 : Forces 13 101 13 [1,9,0,8,6,11,4,0,7,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step231780 : Forces 13 101 12 [1,9,0,8,6,11,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step326294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326296⟩, True.intro⟩, step326297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326298 : Forces 13 101 13 [1,9,0,8,6,0,4,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step326299 : Forces 13 101 13 [1,9,12,8,6,0,4,11,7,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step326300 : Forces 13 101 13 [1,9,0,8,6,12,4,11,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step326301 : Forces 13 101 13 [1,9,0,8,6,0,4,11,7,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231781 : Forces 13 101 12 [1,9,0,8,6,0,4,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step326298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326299⟩, True.intro⟩, True.intro⟩, step326300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231782 : Forces 13 101 12 [1,9,0,8,6,0,4,0,7,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step151767 : Forces 13 101 11 [1,9,0,8,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step231778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231779⟩, True.intro⟩, True.intro⟩, step231780⟩, True.intro⟩, step231781⟩, True.intro⟩, step231782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89113 : Forces 13 101 10 [1,9,0,8,6,0,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151767
  decide +kernel

theorem step151768 : Forces 13 101 11 [1,0,9,8,6,0,4,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step326302 : Forces 13 101 13 [1,10,9,8,6,0,4,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326303 : Forces 13 101 13 [1,10,9,8,6,12,4,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step326304 : Forces 13 101 13 [1,10,9,8,6,0,4,12,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step326305 : Forces 13 101 13 [1,10,9,8,6,0,4,0,7,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step231783 : Forces 13 101 12 [1,10,9,8,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step326302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326303⟩, True.intro⟩, step326304⟩, True.intro⟩, step326305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151769 : Forces 13 101 11 [1,10,9,8,6,0,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step231783
  decide +kernel

theorem step151770 : Forces 13 101 11 [1,0,9,8,6,10,4,0,7,0,3,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step151771 : Forces 13 101 11 [1,0,9,8,6,0,4,10,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step151772 : Forces 13 101 11 [1,0,9,8,6,0,4,0,7,10,3,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step89114 : Forces 13 101 10 [1,0,9,8,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step151768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151770⟩, True.intro⟩, step151771⟩, True.intro⟩, step151772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89115 : Forces 13 101 10 [1,0,0,8,6,9,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0xc98a49325071283084145922082),(834,p 0x64c524992838841858e1882)] ?_
  decide +kernel

theorem step89116 : Forces 13 101 10 [1,0,0,8,6,0,4,9,7,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step89117 : Forces 13 101 10 [1,0,0,8,6,0,4,0,7,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step42911 : Forces 13 101 9 [1,0,0,8,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step89112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89113⟩, step89114⟩, True.intro⟩, True.intro⟩, step89115⟩, True.intro⟩, step89116⟩, True.intro⟩, step89117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89118 : Forces 13 101 10 [1,0,0,0,6,8,4,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step231784 : Forces 13 101 12 [1,9,0,0,6,8,4,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step392422 : Forces 13 101 14 [1,9,11,0,6,8,4,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step442632 : Forces 13 101 16 [1,9,11,13,6,8,4,0,7,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step442633 : Forces 13 101 16 [1,9,11,13,6,8,4,15,7,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step442634 : Forces 13 101 16 [1,9,11,13,6,8,4,0,7,15,3,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step427261 : Forces 13 101 15 [1,9,11,13,6,8,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step442632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442633⟩, True.intro⟩, step442634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392423 : Forces 13 101 14 [1,9,11,13,6,8,4,0,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step427261
  decide +kernel

theorem step392424 : Forces 13 101 14 [1,9,11,0,6,8,4,13,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step392425 : Forces 13 101 14 [1,9,11,0,6,8,4,0,7,13,3,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step326306 : Forces 13 101 13 [1,9,11,0,6,8,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step392422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392423⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392424⟩, True.intro⟩, step392425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231785 : Forces 13 101 12 [1,9,11,0,6,8,4,0,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step326306
  decide +kernel

theorem step392426 : Forces 13 101 14 [1,9,0,11,6,8,4,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step392427 : Forces 13 101 14 [1,9,13,11,6,8,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step392428 : Forces 13 101 14 [1,9,0,11,6,8,4,13,7,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step392429 : Forces 13 101 14 [1,9,0,11,6,8,4,0,7,13,3,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step326307 : Forces 13 101 13 [1,9,0,11,6,8,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step392426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392428⟩, True.intro⟩, step392429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231786 : Forces 13 101 12 [1,9,0,11,6,8,4,0,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step326307
  decide +kernel

theorem step231787 : Forces 13 101 12 [1,9,0,0,6,8,4,11,7,0,3,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step231788 : Forces 13 101 12 [1,9,0,0,6,8,4,0,7,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step151773 : Forces 13 101 11 [1,9,0,0,6,8,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step231784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231785⟩, step231786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231787⟩, True.intro⟩, step231788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89119 : Forces 13 101 10 [1,9,0,0,6,8,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151773
  decide +kernel

theorem step151774 : Forces 13 101 11 [1,0,9,0,6,8,4,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step392430 : Forces 13 101 14 [1,10,9,0,6,8,4,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step392431 : Forces 13 101 14 [1,10,9,13,6,8,4,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step392432 : Forces 13 101 14 [1,10,9,0,6,8,4,13,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step392433 : Forces 13 101 14 [1,10,9,0,6,8,4,0,7,13,3,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step326308 : Forces 13 101 13 [1,10,9,0,6,8,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step392430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392432⟩, True.intro⟩, step392433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231789 : Forces 13 101 12 [1,10,9,0,6,8,4,0,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step326308
  decide +kernel

theorem step151775 : Forces 13 101 11 [1,10,9,0,6,8,4,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step231789
  decide +kernel

theorem step151776 : Forces 13 101 11 [1,0,9,10,6,8,4,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step151777 : Forces 13 101 11 [1,0,9,0,6,8,4,10,7,0,3,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step151778 : Forces 13 101 11 [1,0,9,0,6,8,4,0,7,10,3,2] [] Required := by
  refine priced 10000 [(833,p 0xb92838d14830e1882),(278,p 0x990838d14830e1882),(833,p 0x990838b14830e1882),(556,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step89120 : Forces 13 101 10 [1,0,9,0,6,8,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step151774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151775⟩, True.intro⟩, step151776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151777⟩, True.intro⟩, step151778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89121 : Forces 13 101 10 [1,0,0,9,6,8,4,0,7,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0xc98a49325071283084145922082),(834,p 0x64c524992838841858e1882)] ?_
  decide +kernel

theorem step89122 : Forces 13 101 10 [1,0,0,0,6,8,4,9,7,0,3,2] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c31452689e3882),(227,p 0x3262922d481e58e1882),(1591,p 0x38a1082)] ?_
  decide +kernel

theorem step89123 : Forces 13 101 10 [1,0,0,0,6,8,4,0,7,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step42912 : Forces 13 101 9 [1,0,0,0,6,8,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step89118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89119⟩, step89120⟩, step89121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89122⟩, True.intro⟩, step89123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42913 : Forces 13 101 9 [1,0,0,0,6,0,4,8,7,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0x326292314818a39324c5227962882),(277,p 0x326292314818a39324c51e5962882),(1389,p 0x38a1082)] ?_
  decide +kernel

theorem step42914 : Forces 13 101 9 [1,0,0,0,6,0,4,0,7,8,3,2] [] Required := by
  refine priced 10001 [(1429,p 0xa92838f1cc51a58e1882),(714,p 0x990838f18c51638e1882),(714,p 0x421018c61638a1082)] ?_
  decide +kernel

theorem step19267 : Forces 13 101 8 [1,0,0,0,6,0,4,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step42908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42909⟩, step42910⟩, step42911⟩, True.intro⟩, step42912⟩, True.intro⟩, step42913⟩, True.intro⟩, step42914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42915 : Forces 13 101 9 [1,0,0,0,6,0,4,0,0,7,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step231790 : Forces 13 101 12 [1,8,0,0,6,0,4,0,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step392434 : Forces 13 101 14 [1,8,11,0,6,0,4,0,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step392435 : Forces 13 101 14 [1,8,11,13,6,0,4,0,0,7,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step392436 : Forces 13 101 14 [1,8,11,0,6,13,4,0,0,7,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step427262 : Forces 13 101 15 [1,8,11,0,6,0,4,13,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step427263 : Forces 13 101 15 [1,8,11,14,6,0,4,13,0,7,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step427264 : Forces 13 101 15 [1,8,11,0,6,14,4,13,0,7,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step427265 : Forces 13 101 15 [1,8,11,0,6,0,4,13,14,7,3,2] [] Required := by
  refine priced 4 [(1,p 0xf1cc5162106)] ?_
  decide +kernel

theorem step392437 : Forces 13 101 14 [1,8,11,0,6,0,4,13,0,7,3,2] [] Required := by
  refine splitGap ?_ step427262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427263⟩, True.intro⟩, step427264⟩, True.intro⟩, True.intro⟩, step427265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392438 : Forces 13 101 14 [1,8,11,0,6,0,4,0,13,7,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step326309 : Forces 13 101 13 [1,8,11,0,6,0,4,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step392434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392435⟩, True.intro⟩, step392436⟩, True.intro⟩, step392437⟩, step392438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231791 : Forces 13 101 12 [1,8,11,0,6,0,4,0,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step326309
  decide +kernel

theorem step392439 : Forces 13 101 14 [1,8,0,11,6,0,4,0,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step427266 : Forces 13 101 15 [1,8,13,11,6,0,4,0,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step427267 : Forces 13 101 15 [1,8,13,11,6,14,4,0,0,7,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step442635 : Forces 13 101 16 [1,8,13,11,6,0,4,14,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step442636 : Forces 13 101 16 [1,8,13,11,6,15,4,14,0,7,3,2] [] Required := by
  refine collision 0 4 5 8 33 ?_
  decide +kernel

theorem step442637 : Forces 13 101 16 [1,8,13,11,6,0,4,14,15,7,3,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step427268 : Forces 13 101 15 [1,8,13,11,6,0,4,14,0,7,3,2] [] Required := by
  refine splitGap ?_ step442635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442636⟩, True.intro⟩, True.intro⟩, step442637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427269 : Forces 13 101 15 [1,8,13,11,6,0,4,0,14,7,3,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step392440 : Forces 13 101 14 [1,8,13,11,6,0,4,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step427266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427267⟩, True.intro⟩, step427268⟩, step427269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392441 : Forces 13 101 14 [1,8,0,11,6,13,4,0,0,7,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step392442 : Forces 13 101 14 [1,8,0,11,6,0,4,13,0,7,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step427270 : Forces 13 101 15 [1,8,0,11,6,0,4,0,13,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step427271 : Forces 13 101 15 [1,8,14,11,6,0,4,0,13,7,3,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step427272 : Forces 13 101 15 [1,8,0,11,6,14,4,0,13,7,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step442638 : Forces 13 101 16 [1,8,0,11,6,0,4,14,13,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step442639 : Forces 13 101 16 [1,8,15,11,6,0,4,14,13,7,3,2] [] Required := by
  refine collision 1 3 8 11 23 ?_
  decide +kernel

theorem step442640 : Forces 13 101 16 [1,8,0,11,6,15,4,14,13,7,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step427273 : Forces 13 101 15 [1,8,0,11,6,0,4,14,13,7,3,2] [] Required := by
  refine splitGap ?_ step442638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442639⟩, True.intro⟩, True.intro⟩, step442640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392443 : Forces 13 101 14 [1,8,0,11,6,0,4,0,13,7,3,2] [] Required := by
  refine splitGap ?_ step427270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427271⟩, True.intro⟩, True.intro⟩, step427272⟩, True.intro⟩, step427273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326310 : Forces 13 101 13 [1,8,0,11,6,0,4,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step392439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392440⟩, True.intro⟩, True.intro⟩, step392441⟩, True.intro⟩, step392442⟩, step392443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231792 : Forces 13 101 12 [1,8,0,11,6,0,4,0,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step326310
  decide +kernel

theorem step231793 : Forces 13 101 12 [1,8,0,0,6,11,4,0,0,7,3,2] [] Required := by
  refine priced 8 [(1,p 0x32890838b1c318818c2),(1,p 0x2a890838b1c318818c2),(2,p 0x4d121071618c6)] ?_
  decide +kernel

theorem step231794 : Forces 13 101 12 [1,8,0,0,6,0,4,11,0,7,3,2] [] Required := by
  refine priced 1 [(1,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step231795 : Forces 13 101 12 [1,8,0,0,6,0,4,0,11,7,3,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step151779 : Forces 13 101 11 [1,8,0,0,6,0,4,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step231790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231791⟩, step231792⟩, True.intro⟩, step231793⟩, True.intro⟩, step231794⟩, step231795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89124 : Forces 13 101 10 [1,8,0,0,6,0,4,0,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step151779
  decide +kernel

theorem step42916 : Forces 13 101 9 [1,8,0,0,6,0,4,0,0,7,3,2] [] Required := by
  refine advance 0 2 ?_ step89124
  decide +kernel

theorem step89125 : Forces 13 101 10 [1,0,8,0,6,0,4,0,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step89126 : Forces 13 101 10 [1,9,8,0,6,0,4,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step89127 : Forces 13 101 10 [1,0,8,9,6,0,4,0,0,7,3,2] [] Required := by
  refine priced 10001 [(227,p 0xcb2620e44831439881cc3162882),(228,p 0xcb25a0e44831439881cc3162882),(227,p 0xcb25a0e448314398818c3162882),(1136,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step89128 : Forces 13 101 10 [1,0,8,0,6,9,4,0,0,7,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(834,p 0x5d3210710830b14830e1882),(833,p 0x553210710830b10830e1882)] ?_
  decide +kernel

theorem step231796 : Forces 13 101 12 [1,0,8,0,6,0,4,9,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step231797 : Forces 13 101 12 [1,11,8,0,6,0,4,9,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step231798 : Forces 13 101 12 [1,0,8,11,6,0,4,9,0,7,3,2] [] Required := by
  refine priced 10004 [(217,p 0x64c4a0624e4c831441881cc3162882),(653,p 0x64c4a05a4e448314398818c3162882),(1521,p 0x18c60a1082)] ?_
  decide +kernel

theorem step231799 : Forces 13 101 12 [1,0,8,0,6,11,4,9,0,7,3,2] [] Required := by
  refine priced 9998 [(333,p 0x64c4a0624e25261292911c83162882),(667,p 0x192d2812938d14830e1882),(2333,p 0x10840a1082)] ?_
  decide +kernel

theorem step231800 : Forces 13 101 12 [1,0,8,0,6,0,4,9,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step151780 : Forces 13 101 11 [1,0,8,0,6,0,4,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step231796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231797⟩, True.intro⟩, step231798⟩, True.intro⟩, step231799⟩, True.intro⟩, True.intro⟩, step231800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89129 : Forces 13 101 10 [1,0,8,0,6,0,4,9,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step151780
  decide +kernel

theorem step89130 : Forces 13 101 10 [1,0,8,0,6,0,4,0,9,7,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step42917 : Forces 13 101 9 [1,0,8,0,6,0,4,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step89125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89126⟩, True.intro⟩, step89127⟩, True.intro⟩, step89128⟩, True.intro⟩, step89129⟩, step89130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89131 : Forces 13 101 10 [1,0,0,8,6,0,4,0,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c99062873105962882),(1,p 0x194c941c88e62863104922082),(1,p 0x9a6420e3c631438e1882)] ?_
  decide +kernel

theorem step89132 : Forces 13 101 10 [1,9,0,8,6,0,4,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step89133 : Forces 13 101 10 [1,0,9,8,6,0,4,0,0,7,3,2] [] Required := by
  refine priced 10001 [(227,p 0xcb2620e44831439881cc3162882),(228,p 0xcb25a0e44831439881cc3162882),(227,p 0xcb25a0e448314398818c3162882),(1136,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step89134 : Forces 13 101 10 [1,0,0,8,6,9,4,0,0,7,3,2] [] Required := by
  refine priced 9998 [(517,p 0x65931071083084146962882),(345,p 0x1944841c58e1882),(862,p 0x1544841c48a1082),(690,p 0x4c842038a1082),(689,p 0x842038a1082)] ?_
  decide +kernel

theorem step89135 : Forces 13 101 10 [1,0,0,8,6,0,4,9,0,7,3,2] [] Required := by
  refine priced 9998 [(833,p 0xc98940c49c89062883106962882),(1667,p 0x631838a1082)] ?_
  decide +kernel

theorem step89136 : Forces 13 101 10 [1,0,0,8,6,0,4,0,9,7,3,2] [] Required := by
  refine priced 25 [(1,p 0x64c41c99062873106962882),(3,p 0x4c941c78e628631058e1882)] ?_
  decide +kernel

theorem step42918 : Forces 13 101 9 [1,0,0,8,6,0,4,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step89131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89132⟩, step89133⟩, True.intro⟩, True.intro⟩, step89134⟩, True.intro⟩, step89135⟩, step89136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42919 : Forces 13 101 9 [1,0,0,0,6,8,4,0,0,7,3,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step42920 : Forces 13 101 9 [1,0,0,0,6,0,4,8,0,7,3,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step42921 : Forces 13 101 9 [1,0,0,0,6,0,4,0,8,7,3,2] [] Required := by
  refine priced 10001 [(1429,p 0xa92838f1cc51a58e1882),(714,p 0x990838f18c51638e1882),(714,p 0x421018c61638a1082)] ?_
  decide +kernel

theorem step19268 : Forces 13 101 8 [1,0,0,0,6,0,4,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step42915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42916⟩, step42917⟩, step42918⟩, True.intro⟩, step42919⟩, True.intro⟩, step42920⟩, step42921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19269 : Forces 13 101 8 [1,0,0,0,0,6,4,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92838941889e5962882),(1,p 0xcb2992838841879a4922082),(1,p 0x6534c841c69638e1882)] ?_
  decide +kernel

end Pure13L101
