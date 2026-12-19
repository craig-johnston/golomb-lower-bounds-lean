import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43463 : Forces 13 101 9 [1,0,0,0,7,0,6,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step153694 : Forces 13 101 11 [1,8,0,0,7,0,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step235245 : Forces 13 101 12 [1,8,10,0,7,0,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step235246 : Forces 13 101 12 [1,8,10,11,7,0,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step235247 : Forces 13 101 12 [1,8,10,0,7,11,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step330927 : Forces 13 101 13 [1,8,10,0,7,0,6,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step330928 : Forces 13 101 13 [1,8,10,12,7,0,6,11,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step330929 : Forces 13 101 13 [1,8,10,0,7,12,6,11,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step330930 : Forces 13 101 13 [1,8,10,0,7,0,6,11,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step235248 : Forces 13 101 12 [1,8,10,0,7,0,6,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330928⟩, True.intro⟩, step330929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235249 : Forces 13 101 12 [1,8,10,0,7,0,6,0,4,11,3,2] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step153695 : Forces 13 101 11 [1,8,10,0,7,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step235246⟩, True.intro⟩, step235247⟩, True.intro⟩, step235248⟩, True.intro⟩, step235249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235250 : Forces 13 101 12 [1,8,0,10,7,0,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step330931 : Forces 13 101 13 [1,8,11,10,7,0,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330932 : Forces 13 101 13 [1,8,11,10,7,12,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step395322 : Forces 13 101 14 [1,8,11,10,7,0,6,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step395323 : Forces 13 101 14 [1,8,11,10,7,13,6,12,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step395324 : Forces 13 101 14 [1,8,11,10,7,0,6,12,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step330933 : Forces 13 101 13 [1,8,11,10,7,0,6,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step395322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330934 : Forces 13 101 13 [1,8,11,10,7,0,6,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step235251 : Forces 13 101 12 [1,8,11,10,7,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330932⟩, True.intro⟩, step330933⟩, True.intro⟩, step330934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235252 : Forces 13 101 12 [1,8,0,10,7,11,6,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step235253 : Forces 13 101 12 [1,8,0,10,7,0,6,11,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step235254 : Forces 13 101 12 [1,8,0,10,7,0,6,0,4,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e3c7314318824318818c2),(1,p 0x1325071e318a24318818c2)] ?_
  decide +kernel

theorem step153696 : Forces 13 101 11 [1,8,0,10,7,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235251⟩, True.intro⟩, True.intro⟩, step235252⟩, True.intro⟩, step235253⟩, True.intro⟩, step235254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235255 : Forces 13 101 12 [1,8,0,0,7,10,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step330935 : Forces 13 101 13 [1,8,11,0,7,10,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330936 : Forces 13 101 13 [1,8,11,12,7,10,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step330937 : Forces 13 101 13 [1,8,11,0,7,10,6,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step330938 : Forces 13 101 13 [1,8,11,0,7,10,6,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step235256 : Forces 13 101 12 [1,8,11,0,7,10,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330937⟩, True.intro⟩, step330938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330939 : Forces 13 101 13 [1,8,0,11,7,10,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330940 : Forces 13 101 13 [1,8,12,11,7,10,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step330941 : Forces 13 101 13 [1,8,0,11,7,10,6,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step330942 : Forces 13 101 13 [1,8,0,11,7,10,6,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step235257 : Forces 13 101 12 [1,8,0,11,7,10,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330941⟩, True.intro⟩, step330942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235258 : Forces 13 101 12 [1,8,0,0,7,10,6,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step235259 : Forces 13 101 12 [1,8,0,0,7,10,6,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step153697 : Forces 13 101 11 [1,8,0,0,7,10,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235256⟩, step235257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235258⟩, True.intro⟩, step235259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235260 : Forces 13 101 12 [1,8,0,0,7,0,6,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step235261 : Forces 13 101 12 [1,8,11,0,7,0,6,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step330943 : Forces 13 101 13 [1,8,0,11,7,0,6,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step330944 : Forces 13 101 13 [1,8,12,11,7,0,6,10,4,0,3,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step330945 : Forces 13 101 13 [1,8,0,11,7,12,6,10,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step330946 : Forces 13 101 13 [1,8,0,11,7,0,6,10,4,12,3,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step235262 : Forces 13 101 12 [1,8,0,11,7,0,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330944⟩, True.intro⟩, True.intro⟩, step330945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330947 : Forces 13 101 13 [1,8,0,0,7,11,6,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step330948 : Forces 13 101 13 [1,8,12,0,7,11,6,10,4,0,3,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step330949 : Forces 13 101 13 [1,8,0,12,7,11,6,10,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step330950 : Forces 13 101 13 [1,8,0,0,7,11,6,10,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step235263 : Forces 13 101 12 [1,8,0,0,7,11,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330948⟩, step330949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235264 : Forces 13 101 12 [1,8,0,0,7,0,6,10,4,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step153698 : Forces 13 101 11 [1,8,0,0,7,0,6,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step235260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235261⟩, step235262⟩, True.intro⟩, step235263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153699 : Forces 13 101 11 [1,8,0,0,7,0,6,0,4,10,3,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step90458 : Forces 13 101 10 [1,8,0,0,7,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153695⟩, step153696⟩, True.intro⟩, step153697⟩, True.intro⟩, step153698⟩, True.intro⟩, step153699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43464 : Forces 13 101 9 [1,8,0,0,7,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90458
  decide +kernel

theorem step90459 : Forces 13 101 10 [1,0,8,0,7,0,6,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step235265 : Forces 13 101 12 [1,9,8,0,7,0,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step235266 : Forces 13 101 12 [1,9,8,11,7,0,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step235267 : Forces 13 101 12 [1,9,8,0,7,11,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step235268 : Forces 13 101 12 [1,9,8,0,7,0,6,11,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step235269 : Forces 13 101 12 [1,9,8,0,7,0,6,0,4,11,3,2] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step153700 : Forces 13 101 11 [1,9,8,0,7,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step235266⟩, True.intro⟩, step235267⟩, True.intro⟩, step235268⟩, True.intro⟩, step235269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90460 : Forces 13 101 10 [1,9,8,0,7,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153700
  decide +kernel

theorem step153701 : Forces 13 101 11 [1,0,8,9,7,0,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step330951 : Forces 13 101 13 [1,10,8,9,7,0,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330952 : Forces 13 101 13 [1,10,8,9,7,12,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step330953 : Forces 13 101 13 [1,10,8,9,7,0,6,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step330954 : Forces 13 101 13 [1,10,8,9,7,0,6,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step235270 : Forces 13 101 12 [1,10,8,9,7,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330952⟩, True.intro⟩, step330953⟩, True.intro⟩, step330954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153702 : Forces 13 101 11 [1,10,8,9,7,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step235270
  decide +kernel

theorem step153703 : Forces 13 101 11 [1,0,8,9,7,10,6,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step153704 : Forces 13 101 11 [1,0,8,9,7,0,6,10,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step153705 : Forces 13 101 11 [1,0,8,9,7,0,6,0,4,10,3,2] [] Required := by
  refine collision 2 4 8 11 17 ?_
  decide +kernel

theorem step90461 : Forces 13 101 10 [1,0,8,9,7,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153703⟩, True.intro⟩, step153704⟩, True.intro⟩, step153705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153706 : Forces 13 101 11 [1,0,8,0,7,9,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step330955 : Forces 13 101 13 [1,10,8,0,7,9,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330956 : Forces 13 101 13 [1,10,8,12,7,9,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step330957 : Forces 13 101 13 [1,10,8,0,7,9,6,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step330958 : Forces 13 101 13 [1,10,8,0,7,9,6,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step235271 : Forces 13 101 12 [1,10,8,0,7,9,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330957⟩, True.intro⟩, step330958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153707 : Forces 13 101 11 [1,10,8,0,7,9,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step235271
  decide +kernel

theorem step153708 : Forces 13 101 11 [1,0,8,10,7,9,6,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x32629264941c4a0c2105162882),(666,p 0x193149264a0e2106122082)] ?_
  decide +kernel

theorem step153709 : Forces 13 101 11 [1,0,8,0,7,9,6,10,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step153710 : Forces 13 101 11 [1,0,8,0,7,9,6,0,4,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step90462 : Forces 13 101 10 [1,0,8,0,7,9,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153707⟩, True.intro⟩, step153708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153709⟩, True.intro⟩, step153710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90463 : Forces 13 101 10 [1,0,8,0,7,0,6,9,4,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f1883162882),(834,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step90464 : Forces 13 101 10 [1,0,8,0,7,0,6,0,4,9,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step43465 : Forces 13 101 9 [1,0,8,0,7,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90460⟩, True.intro⟩, step90461⟩, True.intro⟩, step90462⟩, True.intro⟩, step90463⟩, True.intro⟩, step90464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90465 : Forces 13 101 10 [1,0,0,8,7,0,6,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step235272 : Forces 13 101 12 [1,9,0,8,7,0,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step330959 : Forces 13 101 13 [1,9,11,8,7,0,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330960 : Forces 13 101 13 [1,9,11,8,7,12,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step395325 : Forces 13 101 14 [1,9,11,8,7,0,6,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step395326 : Forces 13 101 14 [1,9,11,8,7,13,6,12,4,0,3,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step395327 : Forces 13 101 14 [1,9,11,8,7,0,6,12,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step330961 : Forces 13 101 13 [1,9,11,8,7,0,6,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step395325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330962 : Forces 13 101 13 [1,9,11,8,7,0,6,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step235273 : Forces 13 101 12 [1,9,11,8,7,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330960⟩, True.intro⟩, step330961⟩, True.intro⟩, step330962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330963 : Forces 13 101 13 [1,9,0,8,7,11,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330964 : Forces 13 101 13 [1,9,12,8,7,11,6,0,4,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step330965 : Forces 13 101 13 [1,9,0,8,7,11,6,12,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step330966 : Forces 13 101 13 [1,9,0,8,7,11,6,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step235274 : Forces 13 101 12 [1,9,0,8,7,11,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330965⟩, True.intro⟩, step330966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235275 : Forces 13 101 12 [1,9,0,8,7,0,6,11,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step235276 : Forces 13 101 12 [1,9,0,8,7,0,6,0,4,11,3,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step153711 : Forces 13 101 11 [1,9,0,8,7,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235273⟩, True.intro⟩, True.intro⟩, step235274⟩, True.intro⟩, step235275⟩, True.intro⟩, step235276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90466 : Forces 13 101 10 [1,9,0,8,7,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153711
  decide +kernel

theorem step153712 : Forces 13 101 11 [1,0,9,8,7,0,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step330967 : Forces 13 101 13 [1,10,9,8,7,0,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330968 : Forces 13 101 13 [1,10,9,8,7,12,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step395328 : Forces 13 101 14 [1,10,9,8,7,0,6,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step395329 : Forces 13 101 14 [1,10,9,8,7,13,6,12,4,0,3,2] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step395330 : Forces 13 101 14 [1,10,9,8,7,0,6,12,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step330969 : Forces 13 101 13 [1,10,9,8,7,0,6,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step395328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330970 : Forces 13 101 13 [1,10,9,8,7,0,6,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step235277 : Forces 13 101 12 [1,10,9,8,7,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330968⟩, True.intro⟩, step330969⟩, True.intro⟩, step330970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153713 : Forces 13 101 11 [1,10,9,8,7,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step235277
  decide +kernel

theorem step153714 : Forces 13 101 11 [1,0,9,8,7,10,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step153715 : Forces 13 101 11 [1,0,9,8,7,0,6,10,4,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931441881cc3162882),(277,p 0xc98a48c520628e4c8314398818c3162882)] ?_
  decide +kernel

theorem step153716 : Forces 13 101 11 [1,0,9,8,7,0,6,0,4,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step90467 : Forces 13 101 10 [1,0,9,8,7,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153714⟩, True.intro⟩, step153715⟩, True.intro⟩, step153716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90468 : Forces 13 101 10 [1,0,0,8,7,9,6,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step90469 : Forces 13 101 10 [1,0,0,8,7,0,6,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step90470 : Forces 13 101 10 [1,0,0,8,7,0,6,0,4,9,3,2] [] Required := by
  refine priced 25 [(1,p 0x64c41c99062873106962882),(3,p 0x4c941c78e628631058e1882)] ?_
  decide +kernel

theorem step43466 : Forces 13 101 9 [1,0,0,8,7,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90466⟩, step90467⟩, True.intro⟩, True.intro⟩, step90468⟩, True.intro⟩, step90469⟩, True.intro⟩, step90470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90471 : Forces 13 101 10 [1,0,0,0,7,8,6,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step235278 : Forces 13 101 12 [1,9,0,0,7,8,6,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step235279 : Forces 13 101 12 [1,9,11,0,7,8,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step330971 : Forces 13 101 13 [1,9,0,11,7,8,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330972 : Forces 13 101 13 [1,9,12,11,7,8,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step330973 : Forces 13 101 13 [1,9,0,11,7,8,6,12,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step330974 : Forces 13 101 13 [1,9,0,11,7,8,6,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step235280 : Forces 13 101 12 [1,9,0,11,7,8,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330973⟩, True.intro⟩, step330974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235281 : Forces 13 101 12 [1,9,0,0,7,8,6,11,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step235282 : Forces 13 101 12 [1,9,0,0,7,8,6,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step153717 : Forces 13 101 11 [1,9,0,0,7,8,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step235278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235279⟩, step235280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235281⟩, True.intro⟩, step235282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90472 : Forces 13 101 10 [1,9,0,0,7,8,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153717
  decide +kernel

theorem step153718 : Forces 13 101 11 [1,0,9,0,7,8,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step330975 : Forces 13 101 13 [1,10,9,0,7,8,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330976 : Forces 13 101 13 [1,10,9,12,7,8,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step395331 : Forces 13 101 14 [1,10,9,0,7,8,6,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step395332 : Forces 13 101 14 [1,10,9,13,7,8,6,12,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step395333 : Forces 13 101 14 [1,10,9,0,7,8,6,12,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step330977 : Forces 13 101 13 [1,10,9,0,7,8,6,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step395331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330978 : Forces 13 101 13 [1,10,9,0,7,8,6,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step235283 : Forces 13 101 12 [1,10,9,0,7,8,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330977⟩, True.intro⟩, step330978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153719 : Forces 13 101 11 [1,10,9,0,7,8,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step235283
  decide +kernel

theorem step153720 : Forces 13 101 11 [1,0,9,10,7,8,6,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x32629264941c4a0c2105162882),(666,p 0x193149264a0e2106122082)] ?_
  decide +kernel

theorem step153721 : Forces 13 101 11 [1,0,9,0,7,8,6,10,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step153722 : Forces 13 101 11 [1,0,9,0,7,8,6,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step90473 : Forces 13 101 10 [1,0,9,0,7,8,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153719⟩, True.intro⟩, step153720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153721⟩, True.intro⟩, step153722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153723 : Forces 13 101 11 [1,0,0,9,7,8,6,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a49925071283084145962882),(1,p 0x64c52499283884184922082),(1,p 0x62944c841c38e1882)] ?_
  decide +kernel

theorem step330979 : Forces 13 101 13 [1,10,0,9,7,8,6,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330980 : Forces 13 101 13 [1,10,12,9,7,8,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step330981 : Forces 13 101 13 [1,10,0,9,7,8,6,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step330982 : Forces 13 101 13 [1,10,0,9,7,8,6,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step235284 : Forces 13 101 12 [1,10,0,9,7,8,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330981⟩, True.intro⟩, step330982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153724 : Forces 13 101 11 [1,10,0,9,7,8,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step235284
  decide +kernel

theorem step153725 : Forces 13 101 11 [1,0,10,9,7,8,6,0,4,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x32629264941c4a0c2105162882),(666,p 0x193149264a0e2106122082)] ?_
  decide +kernel

theorem step153726 : Forces 13 101 11 [1,0,0,9,7,8,6,10,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step153727 : Forces 13 101 11 [1,0,0,9,7,8,6,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step90474 : Forces 13 101 10 [1,0,0,9,7,8,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153724⟩, step153725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153726⟩, True.intro⟩, step153727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90475 : Forces 13 101 10 [1,0,0,0,7,8,6,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step90476 : Forces 13 101 10 [1,0,0,0,7,8,6,0,4,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step43467 : Forces 13 101 9 [1,0,0,0,7,8,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90472⟩, step90473⟩, step90474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90475⟩, True.intro⟩, step90476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43468 : Forces 13 101 9 [1,0,0,0,7,0,6,8,4,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0x326292314818a39324c5227962882),(277,p 0x326292314818a39324c51e5962882),(1389,p 0x38a1082)] ?_
  decide +kernel

theorem step43469 : Forces 13 101 9 [1,0,0,0,7,0,6,0,4,8,3,2] [] Required := by
  refine priced 10001 [(1429,p 0xa92838f1cc51a58e1882),(714,p 0x990838f18c51638e1882),(714,p 0x421018c61638a1082)] ?_
  decide +kernel

theorem step19395 : Forces 13 101 8 [1,0,0,0,7,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step43463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43464⟩, step43465⟩, step43466⟩, True.intro⟩, step43467⟩, True.intro⟩, step43468⟩, True.intro⟩, step43469⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
