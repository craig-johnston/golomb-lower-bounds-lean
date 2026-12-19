import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43398 : Forces 13 101 9 [1,0,0,0,6,0,7,0,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step153408 : Forces 13 101 11 [1,8,0,0,6,0,7,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step234790 : Forces 13 101 12 [1,8,10,0,6,0,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step330257 : Forces 13 101 13 [1,8,10,11,6,0,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330258 : Forces 13 101 13 [1,8,10,11,6,12,7,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step330259 : Forces 13 101 13 [1,8,10,11,6,0,7,12,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step330260 : Forces 13 101 13 [1,8,10,11,6,0,7,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234791 : Forces 13 101 12 [1,8,10,11,6,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330258⟩, True.intro⟩, step330259⟩, True.intro⟩, step330260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234792 : Forces 13 101 12 [1,8,10,0,6,11,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step234793 : Forces 13 101 12 [1,8,10,0,6,0,7,11,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step234794 : Forces 13 101 12 [1,8,10,0,6,0,7,0,4,11,3,2] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step153409 : Forces 13 101 11 [1,8,10,0,6,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234791⟩, True.intro⟩, step234792⟩, True.intro⟩, step234793⟩, True.intro⟩, step234794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234795 : Forces 13 101 12 [1,8,0,10,6,0,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step330261 : Forces 13 101 13 [1,8,11,10,6,0,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330262 : Forces 13 101 13 [1,8,11,10,6,12,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step330263 : Forces 13 101 13 [1,8,11,10,6,0,7,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step330264 : Forces 13 101 13 [1,8,11,10,6,0,7,0,4,12,3,2] [] Required := by
  refine collision 2 4 8 12 21 ?_
  decide +kernel

theorem step234796 : Forces 13 101 12 [1,8,11,10,6,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330262⟩, True.intro⟩, step330263⟩, True.intro⟩, step330264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330265 : Forces 13 101 13 [1,8,0,10,6,11,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step395120 : Forces 13 101 14 [1,8,12,10,6,11,7,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step395121 : Forces 13 101 14 [1,8,12,10,6,11,7,13,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step395122 : Forces 13 101 14 [1,8,12,10,6,11,7,0,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step330266 : Forces 13 101 13 [1,8,12,10,6,11,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step395120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395121⟩, True.intro⟩, step395122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330267 : Forces 13 101 13 [1,8,0,10,6,11,7,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step330268 : Forces 13 101 13 [1,8,0,10,6,11,7,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234797 : Forces 13 101 12 [1,8,0,10,6,11,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330267⟩, True.intro⟩, step330268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330269 : Forces 13 101 13 [1,8,0,10,6,0,7,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step330270 : Forces 13 101 13 [1,8,12,10,6,0,7,11,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step330271 : Forces 13 101 13 [1,8,0,10,6,12,7,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step330272 : Forces 13 101 13 [1,8,0,10,6,0,7,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234798 : Forces 13 101 12 [1,8,0,10,6,0,7,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330270⟩, True.intro⟩, True.intro⟩, step330271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234799 : Forces 13 101 12 [1,8,0,10,6,0,7,0,4,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step153410 : Forces 13 101 11 [1,8,0,10,6,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234796⟩, True.intro⟩, True.intro⟩, step234797⟩, True.intro⟩, step234798⟩, True.intro⟩, step234799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234800 : Forces 13 101 12 [1,8,0,0,6,10,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step330273 : Forces 13 101 13 [1,8,11,0,6,10,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330274 : Forces 13 101 13 [1,8,11,12,6,10,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step330275 : Forces 13 101 13 [1,8,11,0,6,10,7,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step330276 : Forces 13 101 13 [1,8,11,0,6,10,7,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234801 : Forces 13 101 12 [1,8,11,0,6,10,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330275⟩, True.intro⟩, step330276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234802 : Forces 13 101 12 [1,8,0,11,6,10,7,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step330277 : Forces 13 101 13 [1,8,0,0,6,10,7,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step395123 : Forces 13 101 14 [1,8,12,0,6,10,7,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step395124 : Forces 13 101 14 [1,8,12,13,6,10,7,11,4,0,3,2] [] Required := by
  refine collision 0 4 4 8 34 ?_
  decide +kernel

theorem step395125 : Forces 13 101 14 [1,8,12,0,6,10,7,11,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step330278 : Forces 13 101 13 [1,8,12,0,6,10,7,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step395123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330279 : Forces 13 101 13 [1,8,0,12,6,10,7,11,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step330280 : Forces 13 101 13 [1,8,0,0,6,10,7,11,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234803 : Forces 13 101 12 [1,8,0,0,6,10,7,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step330277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330278⟩, step330279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234804 : Forces 13 101 12 [1,8,0,0,6,10,7,0,4,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step153411 : Forces 13 101 11 [1,8,0,0,6,10,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234801⟩, step234802⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234803⟩, True.intro⟩, step234804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234805 : Forces 13 101 12 [1,8,0,0,6,0,7,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step330281 : Forces 13 101 13 [1,8,11,0,6,0,7,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step395126 : Forces 13 101 14 [1,8,11,12,6,0,7,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step395127 : Forces 13 101 14 [1,8,11,12,6,13,7,10,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step395128 : Forces 13 101 14 [1,8,11,12,6,0,7,10,4,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step330282 : Forces 13 101 13 [1,8,11,12,6,0,7,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step395126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330283 : Forces 13 101 13 [1,8,11,0,6,12,7,10,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step330284 : Forces 13 101 13 [1,8,11,0,6,0,7,10,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step234806 : Forces 13 101 12 [1,8,11,0,6,0,7,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step330281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330282⟩, True.intro⟩, step330283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234807 : Forces 13 101 12 [1,8,0,11,6,0,7,10,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step234808 : Forces 13 101 12 [1,8,0,0,6,11,7,10,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step234809 : Forces 13 101 12 [1,8,0,0,6,0,7,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153412 : Forces 13 101 11 [1,8,0,0,6,0,7,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234806⟩, step234807⟩, True.intro⟩, step234808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153413 : Forces 13 101 11 [1,8,0,0,6,0,7,0,4,10,3,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step90273 : Forces 13 101 10 [1,8,0,0,6,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153409⟩, step153410⟩, True.intro⟩, step153411⟩, True.intro⟩, step153412⟩, True.intro⟩, step153413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43399 : Forces 13 101 9 [1,8,0,0,6,0,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90273
  decide +kernel

theorem step90274 : Forces 13 101 10 [1,0,8,0,6,0,7,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step234810 : Forces 13 101 12 [1,9,8,0,6,0,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step234811 : Forces 13 101 12 [1,9,8,11,6,0,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step234812 : Forces 13 101 12 [1,9,8,0,6,11,7,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step234813 : Forces 13 101 12 [1,9,8,0,6,0,7,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step234814 : Forces 13 101 12 [1,9,8,0,6,0,7,0,4,11,3,2] [] Required := by
  refine collision 0 3 8 11 18 ?_
  decide +kernel

theorem step153414 : Forces 13 101 11 [1,9,8,0,6,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234811⟩, True.intro⟩, step234812⟩, True.intro⟩, step234813⟩, True.intro⟩, step234814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90275 : Forces 13 101 10 [1,9,8,0,6,0,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153414
  decide +kernel

theorem step153415 : Forces 13 101 11 [1,0,8,9,6,0,7,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step330285 : Forces 13 101 13 [1,10,8,9,6,0,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330286 : Forces 13 101 13 [1,10,8,9,6,12,7,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step330287 : Forces 13 101 13 [1,10,8,9,6,0,7,12,4,0,3,2] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step330288 : Forces 13 101 13 [1,10,8,9,6,0,7,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step234815 : Forces 13 101 12 [1,10,8,9,6,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330286⟩, True.intro⟩, step330287⟩, True.intro⟩, step330288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153416 : Forces 13 101 11 [1,10,8,9,6,0,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234815
  decide +kernel

theorem step153417 : Forces 13 101 11 [1,0,8,9,6,10,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step153418 : Forces 13 101 11 [1,0,8,9,6,0,7,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step153419 : Forces 13 101 11 [1,0,8,9,6,0,7,0,4,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step90276 : Forces 13 101 10 [1,0,8,9,6,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153417⟩, True.intro⟩, step153418⟩, True.intro⟩, step153419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153420 : Forces 13 101 11 [1,0,8,0,6,9,7,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step330289 : Forces 13 101 13 [1,10,8,0,6,9,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330290 : Forces 13 101 13 [1,10,8,12,6,9,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step330291 : Forces 13 101 13 [1,10,8,0,6,9,7,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step330292 : Forces 13 101 13 [1,10,8,0,6,9,7,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step234816 : Forces 13 101 12 [1,10,8,0,6,9,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330291⟩, True.intro⟩, step330292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153421 : Forces 13 101 11 [1,10,8,0,6,9,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234816
  decide +kernel

theorem step153422 : Forces 13 101 11 [1,0,8,10,6,9,7,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step153423 : Forces 13 101 11 [1,0,8,0,6,9,7,10,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x326292314814a38f1883162882),(527,p 0x19314918a40d1883122082)] ?_
  decide +kernel

theorem step153424 : Forces 13 101 11 [1,0,8,0,6,9,7,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step90277 : Forces 13 101 10 [1,0,8,0,6,9,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153421⟩, True.intro⟩, step153422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153423⟩, True.intro⟩, step153424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90278 : Forces 13 101 10 [1,0,8,0,6,0,7,9,4,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f1883162882),(834,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step90279 : Forces 13 101 10 [1,0,8,0,6,0,7,0,4,9,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step43400 : Forces 13 101 9 [1,0,8,0,6,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90275⟩, True.intro⟩, step90276⟩, True.intro⟩, step90277⟩, True.intro⟩, step90278⟩, True.intro⟩, step90279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90280 : Forces 13 101 10 [1,0,0,8,6,0,7,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step234817 : Forces 13 101 12 [1,9,0,8,6,0,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step330293 : Forces 13 101 13 [1,9,11,8,6,0,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step330294 : Forces 13 101 13 [1,9,11,8,6,12,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step330295 : Forces 13 101 13 [1,9,11,8,6,0,7,12,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step330296 : Forces 13 101 13 [1,9,11,8,6,0,7,0,4,12,3,2] [] Required := by
  refine collision 0 3 8 12 21 ?_
  decide +kernel

theorem step234818 : Forces 13 101 12 [1,9,11,8,6,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330294⟩, True.intro⟩, step330295⟩, True.intro⟩, step330296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330297 : Forces 13 101 13 [1,9,0,8,6,11,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330298 : Forces 13 101 13 [1,9,12,8,6,11,7,0,4,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step330299 : Forces 13 101 13 [1,9,0,8,6,11,7,12,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520528e34518828c2),(625,p 0x64c524629034518828c2),(313,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step330300 : Forces 13 101 13 [1,9,0,8,6,11,7,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step234819 : Forces 13 101 12 [1,9,0,8,6,11,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330299⟩, True.intro⟩, step330300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234820 : Forces 13 101 12 [1,9,0,8,6,0,7,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c9314398834518828c2),(454,p 0xc98a48c520528e4c9314398834518828c2)] ?_
  decide +kernel

theorem step234821 : Forces 13 101 12 [1,9,0,8,6,0,7,0,4,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step153425 : Forces 13 101 11 [1,9,0,8,6,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234818⟩, True.intro⟩, True.intro⟩, step234819⟩, True.intro⟩, step234820⟩, True.intro⟩, step234821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90281 : Forces 13 101 10 [1,9,0,8,6,0,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153425
  decide +kernel

theorem step90282 : Forces 13 101 10 [1,0,9,8,6,0,7,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step153426 : Forces 13 101 11 [1,0,0,8,6,9,7,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a49925071283084145962882),(1,p 0x64c52499283884184922082),(1,p 0x62944c841c38e1882)] ?_
  decide +kernel

theorem step330301 : Forces 13 101 13 [1,10,0,8,6,9,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330302 : Forces 13 101 13 [1,10,12,8,6,9,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 7 22 ?_
  decide +kernel

theorem step330303 : Forces 13 101 13 [1,10,0,8,6,9,7,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step330304 : Forces 13 101 13 [1,10,0,8,6,9,7,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step234822 : Forces 13 101 12 [1,10,0,8,6,9,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330303⟩, True.intro⟩, step330304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153427 : Forces 13 101 11 [1,10,0,8,6,9,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234822
  decide +kernel

theorem step153428 : Forces 13 101 11 [1,0,10,8,6,9,7,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step153429 : Forces 13 101 11 [1,0,0,8,6,9,7,10,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step153430 : Forces 13 101 11 [1,0,0,8,6,9,7,0,4,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step90283 : Forces 13 101 10 [1,0,0,8,6,9,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153427⟩, step153428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153429⟩, True.intro⟩, step153430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90284 : Forces 13 101 10 [1,0,0,8,6,0,7,9,4,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step90285 : Forces 13 101 10 [1,0,0,8,6,0,7,0,4,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step43401 : Forces 13 101 9 [1,0,0,8,6,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90281⟩, step90282⟩, True.intro⟩, True.intro⟩, step90283⟩, True.intro⟩, step90284⟩, True.intro⟩, step90285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90286 : Forces 13 101 10 [1,0,0,0,6,8,7,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step234823 : Forces 13 101 12 [1,9,0,0,6,8,7,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step234824 : Forces 13 101 12 [1,9,11,0,6,8,7,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step330305 : Forces 13 101 13 [1,9,0,11,6,8,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step330306 : Forces 13 101 13 [1,9,12,11,6,8,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step330307 : Forces 13 101 13 [1,9,0,11,6,8,7,12,4,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520528e34518828c2),(625,p 0x64c524629034518828c2),(313,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step330308 : Forces 13 101 13 [1,9,0,11,6,8,7,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step234825 : Forces 13 101 12 [1,9,0,11,6,8,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330307⟩, True.intro⟩, step330308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234826 : Forces 13 101 12 [1,9,0,0,6,8,7,11,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step234827 : Forces 13 101 12 [1,9,0,0,6,8,7,0,4,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step153431 : Forces 13 101 11 [1,9,0,0,6,8,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234824⟩, step234825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234826⟩, True.intro⟩, step234827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90287 : Forces 13 101 10 [1,9,0,0,6,8,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step153431
  decide +kernel

theorem step153432 : Forces 13 101 11 [1,0,9,0,6,8,7,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step330309 : Forces 13 101 13 [1,10,9,0,6,8,7,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step330310 : Forces 13 101 13 [1,10,9,12,6,8,7,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step330311 : Forces 13 101 13 [1,10,9,0,6,8,7,12,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step330312 : Forces 13 101 13 [1,10,9,0,6,8,7,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step234828 : Forces 13 101 12 [1,10,9,0,6,8,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step330309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step330311⟩, True.intro⟩, step330312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153433 : Forces 13 101 11 [1,10,9,0,6,8,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step234828
  decide +kernel

theorem step153434 : Forces 13 101 11 [1,0,9,10,6,8,7,0,4,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step153435 : Forces 13 101 11 [1,0,9,0,6,8,7,10,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step153436 : Forces 13 101 11 [1,0,9,0,6,8,7,0,4,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step90288 : Forces 13 101 10 [1,0,9,0,6,8,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step153433⟩, True.intro⟩, step153434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153435⟩, True.intro⟩, step153436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90289 : Forces 13 101 10 [1,0,0,9,6,8,7,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step90290 : Forces 13 101 10 [1,0,0,0,6,8,7,9,4,0,3,2] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c31452689e3882),(227,p 0x3262922d481e58e1882),(1591,p 0x38a1082)] ?_
  decide +kernel

theorem step90291 : Forces 13 101 10 [1,0,0,0,6,8,7,0,4,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step43402 : Forces 13 101 9 [1,0,0,0,6,8,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step90286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step90287⟩, step90288⟩, step90289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90290⟩, True.intro⟩, step90291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43403 : Forces 13 101 9 [1,0,0,0,6,0,7,8,4,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0x326292314818a39324c5227962882),(277,p 0x326292314818a39324c51e5962882),(1389,p 0x38a1082)] ?_
  decide +kernel

theorem step43404 : Forces 13 101 9 [1,0,0,0,6,0,7,0,4,8,3,2] [] Required := by
  refine priced 10001 [(1429,p 0xa92838f1cc51a58e1882),(714,p 0x990838f18c51638e1882),(714,p 0x421018c61638a1082)] ?_
  decide +kernel

theorem step19380 : Forces 13 101 8 [1,0,0,0,6,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step43398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43399⟩, step43400⟩, step43401⟩, True.intro⟩, step43402⟩, True.intro⟩, step43403⟩, True.intro⟩, step43404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43405 : Forces 13 101 9 [1,0,0,0,6,0,0,7,4,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d320c51e5962882),(1,p 0x3262924d11cc51a4922082),(1,p 0x629444f18c51638e1882)] ?_
  decide +kernel

theorem step153437 : Forces 13 101 11 [1,8,0,0,6,0,0,7,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step330313 : Forces 13 101 13 [1,8,10,0,6,0,0,7,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step330314 : Forces 13 101 13 [1,8,10,12,6,0,0,7,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step330315 : Forces 13 101 13 [1,8,10,0,6,12,0,7,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step330316 : Forces 13 101 13 [1,8,10,0,6,0,12,7,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step330317 : Forces 13 101 13 [1,8,10,0,6,0,0,7,4,12,3,2] [] Required := by
  refine collision 0 3 8 11 19 ?_
  decide +kernel

theorem step234829 : Forces 13 101 12 [1,8,10,0,6,0,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step330313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step330314⟩, True.intro⟩, step330315⟩, step330316⟩, True.intro⟩, True.intro⟩, step330317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153438 : Forces 13 101 11 [1,8,10,0,6,0,0,7,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step234829
  decide +kernel

theorem step153439 : Forces 13 101 11 [1,8,0,10,6,0,0,7,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c9314398834518828c2),(527,p 0x19314918a4134c831431882c518828c2)] ?_
  decide +kernel

theorem step330318 : Forces 13 101 13 [1,8,0,0,6,10,0,7,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step395129 : Forces 13 101 14 [1,8,12,0,6,10,0,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428695 : Forces 13 101 15 [1,8,12,13,6,10,0,7,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428696 : Forces 13 101 15 [1,8,12,13,6,10,14,7,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step428697 : Forces 13 101 15 [1,8,12,13,6,10,0,7,4,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step395130 : Forces 13 101 14 [1,8,12,13,6,10,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step428695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428696⟩, True.intro⟩, True.intro⟩, step428697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395131 : Forces 13 101 14 [1,8,12,0,6,10,13,7,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step395132 : Forces 13 101 14 [1,8,12,0,6,10,0,7,4,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step330319 : Forces 13 101 13 [1,8,12,0,6,10,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step395129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395130⟩, True.intro⟩, True.intro⟩, step395131⟩, True.intro⟩, True.intro⟩, step395132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395133 : Forces 13 101 14 [1,8,0,12,6,10,0,7,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step428698 : Forces 13 101 15 [1,8,13,12,6,10,0,7,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428699 : Forces 13 101 15 [1,8,13,12,6,10,14,7,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step428700 : Forces 13 101 15 [1,8,13,12,6,10,0,7,4,14,3,2] [] Required := by
  refine collision 1 3 8 11 21 ?_
  decide +kernel

theorem step395134 : Forces 13 101 14 [1,8,13,12,6,10,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step428698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428699⟩, True.intro⟩, True.intro⟩, step428700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395135 : Forces 13 101 14 [1,8,0,12,6,10,13,7,4,0,3,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step395136 : Forces 13 101 14 [1,8,0,12,6,10,0,7,4,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step330320 : Forces 13 101 13 [1,8,0,12,6,10,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step395133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395135⟩, True.intro⟩, True.intro⟩, step395136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step330321 : Forces 13 101 13 [1,8,0,0,6,10,12,7,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f34518828c2),(454,p 0x326292314814a38f34518828c2)] ?_
  decide +kernel

theorem step330322 : Forces 13 101 13 [1,8,0,0,6,10,0,7,4,12,3,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step234830 : Forces 13 101 12 [1,8,0,0,6,10,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step330318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step330319⟩, step330320⟩, True.intro⟩, True.intro⟩, step330321⟩, True.intro⟩, True.intro⟩, step330322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153440 : Forces 13 101 11 [1,8,0,0,6,10,0,7,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step234830
  decide +kernel

theorem step153441 : Forces 13 101 11 [1,8,0,0,6,0,10,7,4,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f34518828c2),(834,p 0x18c61218c6)] ?_
  decide +kernel

theorem step153442 : Forces 13 101 11 [1,8,0,0,6,0,0,7,4,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step90292 : Forces 13 101 10 [1,8,0,0,6,0,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step153437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153438⟩, step153439⟩, True.intro⟩, step153440⟩, step153441⟩, True.intro⟩, True.intro⟩, step153442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43406 : Forces 13 101 9 [1,8,0,0,6,0,0,7,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step90292
  decide +kernel

theorem step43407 : Forces 13 101 9 [1,0,8,0,6,0,0,7,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step43408 : Forces 13 101 9 [1,0,0,8,6,0,0,7,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step43409 : Forces 13 101 9 [1,0,0,0,6,8,0,7,4,0,3,2] [] Required := by
  refine priced 9999 [(444,p 0x32629231482649cc24e51e6962882),(223,p 0x32629231482649cc24e51a6922082),(222,p 0x32629231482649cc20e51a6922082),(222,p 0x32629231482649cc20e51a5922082),(445,p 0x38a1082)] ?_
  decide +kernel

theorem step43410 : Forces 13 101 9 [1,0,0,0,6,0,8,7,4,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0x326292314818a39324c5227962882),(277,p 0x326292314818a39324c51e5962882),(1389,p 0x38a1082)] ?_
  decide +kernel

theorem step43411 : Forces 13 101 9 [1,0,0,0,6,0,0,7,4,8,3,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step19381 : Forces 13 101 8 [1,0,0,0,6,0,0,7,4,0,3,2] [] Required := by
  refine splitGap ?_ step43405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43406⟩, step43407⟩, step43408⟩, True.intro⟩, step43409⟩, step43410⟩, True.intro⟩, True.intro⟩, step43411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19382 : Forces 13 101 8 [1,0,0,0,6,0,0,0,4,7,3,2] [] Required := by
  refine priced 10000 [(294,p 0x1965320c51e6962882),(294,p 0x194d11cc51e5962882),(294,p 0x1344f1cc51a58e1882),(883,p 0x1344f18c51638e1882),(294,p 0x113cf18c51638a1082)] ?_
  decide +kernel

theorem step19383 : Forces 13 101 8 [1,0,0,0,0,6,0,0,4,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

end Pure13L101
