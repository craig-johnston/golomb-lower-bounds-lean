import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step127805 : Forces 13 101 11 [1,3,9,0,0,0,5,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step202145 : Forces 13 101 12 [1,3,9,10,0,0,5,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step415229 : Forces 13 101 15 [1,3,9,10,11,0,5,0,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step415230 : Forces 13 101 15 [1,3,9,10,11,14,5,0,7,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step415231 : Forces 13 101 15 [1,3,9,10,11,0,5,14,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step415232 : Forces 13 101 15 [1,3,9,10,11,0,5,0,7,14,6,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step371314 : Forces 13 101 14 [1,3,9,10,11,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step415229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415230⟩, True.intro⟩, step415231⟩, True.intro⟩, step415232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292597 : Forces 13 101 13 [1,3,9,10,11,0,5,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step371314
  decide +kernel

theorem step202146 : Forces 13 101 12 [1,3,9,10,11,0,5,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step292597
  decide +kernel

theorem step415233 : Forces 13 101 15 [1,3,9,10,0,11,5,0,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step436862 : Forces 13 101 16 [1,3,9,10,14,11,5,0,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step436863 : Forces 13 101 16 [1,3,9,10,14,11,5,15,7,0,6,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step436864 : Forces 13 101 16 [1,3,9,10,14,11,5,0,7,15,6,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step415234 : Forces 13 101 15 [1,3,9,10,14,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step436862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436863⟩, True.intro⟩, step436864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415235 : Forces 13 101 15 [1,3,9,10,0,11,5,14,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step415236 : Forces 13 101 15 [1,3,9,10,0,11,5,0,7,14,6,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step371315 : Forces 13 101 14 [1,3,9,10,0,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step415233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415234⟩, True.intro⟩, True.intro⟩, step415235⟩, True.intro⟩, step415236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292598 : Forces 13 101 13 [1,3,9,10,0,11,5,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step371315
  decide +kernel

theorem step202147 : Forces 13 101 12 [1,3,9,10,0,11,5,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step292598
  decide +kernel

theorem step202148 : Forces 13 101 12 [1,3,9,10,0,0,5,11,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step202149 : Forces 13 101 12 [1,3,9,10,0,0,5,0,7,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step127806 : Forces 13 101 11 [1,3,9,10,0,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step202145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202146⟩, step202147⟩, True.intro⟩, step202148⟩, True.intro⟩, step202149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202150 : Forces 13 101 12 [1,3,9,0,10,0,5,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step415237 : Forces 13 101 15 [1,3,9,11,10,0,5,0,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step415238 : Forces 13 101 15 [1,3,9,11,10,14,5,0,7,0,6,2] [] Required := by
  refine collision 0 4 4 6 24 ?_
  decide +kernel

theorem step415239 : Forces 13 101 15 [1,3,9,11,10,0,5,14,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step415240 : Forces 13 101 15 [1,3,9,11,10,0,5,0,7,14,6,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step371316 : Forces 13 101 14 [1,3,9,11,10,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step415237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415238⟩, True.intro⟩, step415239⟩, True.intro⟩, step415240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292599 : Forces 13 101 13 [1,3,9,11,10,0,5,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step371316
  decide +kernel

theorem step202151 : Forces 13 101 12 [1,3,9,11,10,0,5,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step292599
  decide +kernel

theorem step415241 : Forces 13 101 15 [1,3,9,0,10,11,5,0,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step415242 : Forces 13 101 15 [1,3,9,14,10,11,5,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step415243 : Forces 13 101 15 [1,3,9,0,10,11,5,14,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step415244 : Forces 13 101 15 [1,3,9,0,10,11,5,0,7,14,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step371317 : Forces 13 101 14 [1,3,9,0,10,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step415241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415243⟩, True.intro⟩, step415244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292600 : Forces 13 101 13 [1,3,9,0,10,11,5,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step371317
  decide +kernel

theorem step202152 : Forces 13 101 12 [1,3,9,0,10,11,5,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step292600
  decide +kernel

theorem step415245 : Forces 13 101 15 [1,3,9,0,10,0,5,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step415246 : Forces 13 101 15 [1,3,9,14,10,0,5,11,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step436865 : Forces 13 101 16 [1,3,9,0,10,14,5,11,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436866 : Forces 13 101 16 [1,3,9,15,10,14,5,11,7,0,6,2] [] Required := by
  refine collision 1 5 5 9 37 ?_
  decide +kernel

theorem step436867 : Forces 13 101 16 [1,3,9,0,10,14,5,11,7,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step415247 : Forces 13 101 15 [1,3,9,0,10,14,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step436865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436868 : Forces 13 101 16 [1,3,9,0,10,0,5,11,7,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step436869 : Forces 13 101 16 [1,3,9,15,10,0,5,11,7,14,6,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step436870 : Forces 13 101 16 [1,3,9,0,10,15,5,11,7,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step415248 : Forces 13 101 15 [1,3,9,0,10,0,5,11,7,14,6,2] [] Required := by
  refine splitGap ?_ step436868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436869⟩, True.intro⟩, step436870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371318 : Forces 13 101 14 [1,3,9,0,10,0,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step415245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415246⟩, True.intro⟩, step415247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292601 : Forces 13 101 13 [1,3,9,0,10,0,5,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step371318
  decide +kernel

theorem step202153 : Forces 13 101 12 [1,3,9,0,10,0,5,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step292601
  decide +kernel

theorem step202154 : Forces 13 101 12 [1,3,9,0,10,0,5,0,7,11,6,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e3c731458841842082102),(1,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step127807 : Forces 13 101 11 [1,3,9,0,10,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step202150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step202151⟩, True.intro⟩, step202152⟩, True.intro⟩, step202153⟩, True.intro⟩, step202154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127808 : Forces 13 101 11 [1,3,9,0,0,10,5,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step127809 : Forces 13 101 11 [1,3,9,0,0,0,5,10,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step127810 : Forces 13 101 11 [1,3,9,0,0,0,5,0,7,10,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x4c941c79e58841842082102),(1666,p 0x84207962108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step70268 : Forces 13 101 10 [1,3,9,0,0,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step127805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127806⟩, step127807⟩, step127808⟩, True.intro⟩, step127809⟩, True.intro⟩, step127810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127811 : Forces 13 101 11 [1,3,0,9,0,0,5,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step202155 : Forces 13 101 12 [1,3,10,9,0,0,5,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step292602 : Forces 13 101 13 [1,3,10,9,11,0,5,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step292603 : Forces 13 101 13 [1,3,10,9,11,12,5,0,7,0,6,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step292604 : Forces 13 101 13 [1,3,10,9,11,0,5,12,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step292605 : Forces 13 101 13 [1,3,10,9,11,0,5,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step202156 : Forces 13 101 12 [1,3,10,9,11,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step292602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292603⟩, True.intro⟩, step292604⟩, True.intro⟩, step292605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292606 : Forces 13 101 13 [1,3,10,9,0,11,5,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step292607 : Forces 13 101 13 [1,3,10,9,12,11,5,0,7,0,6,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step292608 : Forces 13 101 13 [1,3,10,9,0,11,5,12,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step292609 : Forces 13 101 13 [1,3,10,9,0,11,5,0,7,12,6,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step202157 : Forces 13 101 12 [1,3,10,9,0,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step292606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292607⟩, True.intro⟩, True.intro⟩, step292608⟩, True.intro⟩, step292609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202158 : Forces 13 101 12 [1,3,10,9,0,0,5,11,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step202159 : Forces 13 101 12 [1,3,10,9,0,0,5,0,7,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step127812 : Forces 13 101 11 [1,3,10,9,0,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step202155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202156⟩, step202157⟩, True.intro⟩, step202158⟩, True.intro⟩, step202159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202160 : Forces 13 101 12 [1,3,0,9,10,0,5,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292610 : Forces 13 101 13 [1,3,11,9,10,0,5,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step371319 : Forces 13 101 14 [1,3,11,9,10,12,5,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step371320 : Forces 13 101 14 [1,3,11,9,10,12,5,13,7,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step371321 : Forces 13 101 14 [1,3,11,9,10,12,5,0,7,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step292611 : Forces 13 101 13 [1,3,11,9,10,12,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step371319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371320⟩, True.intro⟩, step371321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292612 : Forces 13 101 13 [1,3,11,9,10,0,5,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step292613 : Forces 13 101 13 [1,3,11,9,10,0,5,0,7,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step202161 : Forces 13 101 12 [1,3,11,9,10,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step292610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292611⟩, True.intro⟩, step292612⟩, True.intro⟩, step292613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292614 : Forces 13 101 13 [1,3,0,9,10,11,5,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step292615 : Forces 13 101 13 [1,3,12,9,10,11,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step292616 : Forces 13 101 13 [1,3,0,9,10,11,5,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step292617 : Forces 13 101 13 [1,3,0,9,10,11,5,0,7,12,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step202162 : Forces 13 101 12 [1,3,0,9,10,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step292614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292616⟩, True.intro⟩, step292617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292618 : Forces 13 101 13 [1,3,0,9,10,0,5,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step292619 : Forces 13 101 13 [1,3,12,9,10,0,5,11,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step371322 : Forces 13 101 14 [1,3,0,9,10,12,5,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371323 : Forces 13 101 14 [1,3,13,9,10,12,5,11,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step371324 : Forces 13 101 14 [1,3,0,9,10,12,5,11,7,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step292620 : Forces 13 101 13 [1,3,0,9,10,12,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step371322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292621 : Forces 13 101 13 [1,3,0,9,10,0,5,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step202163 : Forces 13 101 12 [1,3,0,9,10,0,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step292618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292619⟩, True.intro⟩, True.intro⟩, step292620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202164 : Forces 13 101 12 [1,3,0,9,10,0,5,0,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step127813 : Forces 13 101 11 [1,3,0,9,10,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step202160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202161⟩, True.intro⟩, True.intro⟩, step202162⟩, True.intro⟩, step202163⟩, True.intro⟩, step202164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202165 : Forces 13 101 12 [1,3,0,9,0,10,5,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step202166 : Forces 13 101 12 [1,3,11,9,0,10,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step292622 : Forces 13 101 13 [1,3,0,9,11,10,5,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step292623 : Forces 13 101 13 [1,3,12,9,11,10,5,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step371325 : Forces 13 101 14 [1,3,0,9,11,10,5,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371326 : Forces 13 101 14 [1,3,13,9,11,10,5,12,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step371327 : Forces 13 101 14 [1,3,0,9,11,10,5,12,7,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step292624 : Forces 13 101 13 [1,3,0,9,11,10,5,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step371325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292625 : Forces 13 101 13 [1,3,0,9,11,10,5,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step202167 : Forces 13 101 12 [1,3,0,9,11,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step292622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292624⟩, True.intro⟩, step292625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292626 : Forces 13 101 13 [1,3,0,9,0,10,5,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step292627 : Forces 13 101 13 [1,3,12,9,0,10,5,11,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step371328 : Forces 13 101 14 [1,3,0,9,12,10,5,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371329 : Forces 13 101 14 [1,3,13,9,12,10,5,11,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step371330 : Forces 13 101 14 [1,3,0,9,12,10,5,11,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step292628 : Forces 13 101 13 [1,3,0,9,12,10,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step371328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292629 : Forces 13 101 13 [1,3,0,9,0,10,5,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step202168 : Forces 13 101 12 [1,3,0,9,0,10,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step292626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292627⟩, True.intro⟩, step292628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292630 : Forces 13 101 13 [1,3,0,9,0,10,5,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step292631 : Forces 13 101 13 [1,3,12,9,0,10,5,0,7,11,6,2] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step371331 : Forces 13 101 14 [1,3,0,9,12,10,5,0,7,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step371332 : Forces 13 101 14 [1,3,13,9,12,10,5,0,7,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step371333 : Forces 13 101 14 [1,3,0,9,12,10,5,13,7,11,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step292632 : Forces 13 101 13 [1,3,0,9,12,10,5,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step371331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292633 : Forces 13 101 13 [1,3,0,9,0,10,5,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step202169 : Forces 13 101 12 [1,3,0,9,0,10,5,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step292630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292631⟩, True.intro⟩, step292632⟩, True.intro⟩, True.intro⟩, step292633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127814 : Forces 13 101 11 [1,3,0,9,0,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step202165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202166⟩, True.intro⟩, step202167⟩, True.intro⟩, True.intro⟩, step202168⟩, True.intro⟩, step202169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202170 : Forces 13 101 12 [1,3,0,9,0,0,5,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step202171 : Forces 13 101 12 [1,3,11,9,0,0,5,10,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step292634 : Forces 13 101 13 [1,3,0,9,11,0,5,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step292635 : Forces 13 101 13 [1,3,12,9,11,0,5,10,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step292636 : Forces 13 101 13 [1,3,0,9,11,12,5,10,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step292637 : Forces 13 101 13 [1,3,0,9,11,0,5,10,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step202172 : Forces 13 101 12 [1,3,0,9,11,0,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step292634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292635⟩, True.intro⟩, True.intro⟩, step292636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292638 : Forces 13 101 13 [1,3,0,9,0,11,5,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step292639 : Forces 13 101 13 [1,3,12,9,0,11,5,10,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step371334 : Forces 13 101 14 [1,3,0,9,12,11,5,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371335 : Forces 13 101 14 [1,3,13,9,12,11,5,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step371336 : Forces 13 101 14 [1,3,0,9,12,11,5,10,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step292640 : Forces 13 101 13 [1,3,0,9,12,11,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step371334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292641 : Forces 13 101 13 [1,3,0,9,0,11,5,10,7,12,6,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step202173 : Forces 13 101 12 [1,3,0,9,0,11,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step292638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292639⟩, True.intro⟩, step292640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202174 : Forces 13 101 12 [1,3,0,9,0,0,5,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step127815 : Forces 13 101 11 [1,3,0,9,0,0,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step202170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202171⟩, True.intro⟩, step202172⟩, step202173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202175 : Forces 13 101 12 [1,3,0,9,0,0,5,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step202176 : Forces 13 101 12 [1,3,11,9,0,0,5,0,7,10,6,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step292642 : Forces 13 101 13 [1,3,0,9,11,0,5,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292643 : Forces 13 101 13 [1,3,12,9,11,0,5,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step292644 : Forces 13 101 13 [1,3,0,9,11,12,5,0,7,10,6,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step292645 : Forces 13 101 13 [1,3,0,9,11,0,5,12,7,10,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step202177 : Forces 13 101 12 [1,3,0,9,11,0,5,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step292642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292643⟩, True.intro⟩, True.intro⟩, step292644⟩, True.intro⟩, step292645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202178 : Forces 13 101 12 [1,3,0,9,0,11,5,0,7,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step202179 : Forces 13 101 12 [1,3,0,9,0,0,5,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step127816 : Forces 13 101 11 [1,3,0,9,0,0,5,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step202175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202176⟩, True.intro⟩, step202177⟩, step202178⟩, True.intro⟩, step202179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70269 : Forces 13 101 10 [1,3,0,9,0,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step127811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127812⟩, True.intro⟩, step127813⟩, step127814⟩, True.intro⟩, step127815⟩, True.intro⟩, step127816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127817 : Forces 13 101 11 [1,3,0,0,9,0,5,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step202180 : Forces 13 101 12 [1,3,10,0,9,0,5,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step292646 : Forces 13 101 13 [1,3,10,11,9,0,5,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step292647 : Forces 13 101 13 [1,3,10,11,9,12,5,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step292648 : Forces 13 101 13 [1,3,10,11,9,0,5,12,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step292649 : Forces 13 101 13 [1,3,10,11,9,0,5,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step202181 : Forces 13 101 12 [1,3,10,11,9,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step292646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292647⟩, True.intro⟩, step292648⟩, True.intro⟩, step292649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292650 : Forces 13 101 13 [1,3,10,0,9,11,5,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step292651 : Forces 13 101 13 [1,3,10,12,9,11,5,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step436871 : Forces 13 101 16 [1,3,10,0,9,11,5,12,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436872 : Forces 13 101 16 [1,3,10,15,9,11,5,12,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step436873 : Forces 13 101 16 [1,3,10,0,9,11,5,12,7,15,6,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step415249 : Forces 13 101 15 [1,3,10,0,9,11,5,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step436871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371337 : Forces 13 101 14 [1,3,10,0,9,11,5,12,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step415249
  decide +kernel

theorem step292652 : Forces 13 101 13 [1,3,10,0,9,11,5,12,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step371337
  decide +kernel

theorem step292653 : Forces 13 101 13 [1,3,10,0,9,11,5,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step202182 : Forces 13 101 12 [1,3,10,0,9,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step292650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292652⟩, True.intro⟩, step292653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292654 : Forces 13 101 13 [1,3,10,0,9,0,5,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step436874 : Forces 13 101 16 [1,3,10,12,9,0,5,11,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step436875 : Forces 13 101 16 [1,3,10,12,9,15,5,11,7,0,6,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step436876 : Forces 13 101 16 [1,3,10,12,9,0,5,11,7,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step415250 : Forces 13 101 15 [1,3,10,12,9,0,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step436874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371338 : Forces 13 101 14 [1,3,10,12,9,0,5,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step415250
  decide +kernel

theorem step292655 : Forces 13 101 13 [1,3,10,12,9,0,5,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step371338
  decide +kernel

theorem step436877 : Forces 13 101 16 [1,3,10,0,9,12,5,11,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436878 : Forces 13 101 16 [1,3,10,15,9,12,5,11,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step436879 : Forces 13 101 16 [1,3,10,0,9,12,5,11,7,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step415251 : Forces 13 101 15 [1,3,10,0,9,12,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step436877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371339 : Forces 13 101 14 [1,3,10,0,9,12,5,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step415251
  decide +kernel

theorem step292656 : Forces 13 101 13 [1,3,10,0,9,12,5,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step371339
  decide +kernel

theorem step292657 : Forces 13 101 13 [1,3,10,0,9,0,5,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step202183 : Forces 13 101 12 [1,3,10,0,9,0,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step292654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292655⟩, True.intro⟩, step292656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292658 : Forces 13 101 13 [1,3,10,0,9,0,5,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step292659 : Forces 13 101 13 [1,3,10,12,9,0,5,0,7,11,6,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step292660 : Forces 13 101 13 [1,3,10,0,9,12,5,0,7,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step292661 : Forces 13 101 13 [1,3,10,0,9,0,5,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step202184 : Forces 13 101 12 [1,3,10,0,9,0,5,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step292658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step292659⟩, True.intro⟩, step292660⟩, True.intro⟩, step292661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127818 : Forces 13 101 11 [1,3,10,0,9,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step202180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step202181⟩, True.intro⟩, step202182⟩, True.intro⟩, step202183⟩, True.intro⟩, step202184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202185 : Forces 13 101 12 [1,3,0,10,9,0,5,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292662 : Forces 13 101 13 [1,3,11,10,9,0,5,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step292663 : Forces 13 101 13 [1,3,11,10,9,12,5,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step292664 : Forces 13 101 13 [1,3,11,10,9,0,5,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step292665 : Forces 13 101 13 [1,3,11,10,9,0,5,0,7,12,6,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step202186 : Forces 13 101 12 [1,3,11,10,9,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step292662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292663⟩, True.intro⟩, step292664⟩, True.intro⟩, step292665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292666 : Forces 13 101 13 [1,3,0,10,9,11,5,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step292667 : Forces 13 101 13 [1,3,12,10,9,11,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step292668 : Forces 13 101 13 [1,3,0,10,9,11,5,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step292669 : Forces 13 101 13 [1,3,0,10,9,11,5,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step202187 : Forces 13 101 12 [1,3,0,10,9,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step292666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292668⟩, True.intro⟩, step292669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292670 : Forces 13 101 13 [1,3,0,10,9,0,5,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step292671 : Forces 13 101 13 [1,3,12,10,9,0,5,11,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step371340 : Forces 13 101 14 [1,3,0,10,9,12,5,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371341 : Forces 13 101 14 [1,3,13,10,9,12,5,11,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step371342 : Forces 13 101 14 [1,3,0,10,9,12,5,11,7,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step292672 : Forces 13 101 13 [1,3,0,10,9,12,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step371340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292673 : Forces 13 101 13 [1,3,0,10,9,0,5,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step202188 : Forces 13 101 12 [1,3,0,10,9,0,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step292670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292671⟩, True.intro⟩, True.intro⟩, step292672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202189 : Forces 13 101 12 [1,3,0,10,9,0,5,0,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step127819 : Forces 13 101 11 [1,3,0,10,9,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step202185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202186⟩, True.intro⟩, True.intro⟩, step202187⟩, True.intro⟩, step202188⟩, True.intro⟩, step202189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202190 : Forces 13 101 12 [1,3,0,0,9,10,5,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step202191 : Forces 13 101 12 [1,3,11,0,9,10,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step292674 : Forces 13 101 13 [1,3,0,11,9,10,5,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step292675 : Forces 13 101 13 [1,3,12,11,9,10,5,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step292676 : Forces 13 101 13 [1,3,0,11,9,10,5,12,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step292677 : Forces 13 101 13 [1,3,0,11,9,10,5,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step202192 : Forces 13 101 12 [1,3,0,11,9,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step292674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292676⟩, True.intro⟩, step292677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292678 : Forces 13 101 13 [1,3,0,0,9,10,5,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step292679 : Forces 13 101 13 [1,3,12,0,9,10,5,11,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step371343 : Forces 13 101 14 [1,3,0,12,9,10,5,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371344 : Forces 13 101 14 [1,3,13,12,9,10,5,11,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step371345 : Forces 13 101 14 [1,3,0,12,9,10,5,11,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step292680 : Forces 13 101 13 [1,3,0,12,9,10,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step371343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292681 : Forces 13 101 13 [1,3,0,0,9,10,5,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step202193 : Forces 13 101 12 [1,3,0,0,9,10,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step292678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292679⟩, step292680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202194 : Forces 13 101 12 [1,3,0,0,9,10,5,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step127820 : Forces 13 101 11 [1,3,0,0,9,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step202190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202191⟩, step202192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202193⟩, True.intro⟩, step202194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202195 : Forces 13 101 12 [1,3,0,0,9,0,5,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step202196 : Forces 13 101 12 [1,3,11,0,9,0,5,10,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step292682 : Forces 13 101 13 [1,3,0,11,9,0,5,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step292683 : Forces 13 101 13 [1,3,12,11,9,0,5,10,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step292684 : Forces 13 101 13 [1,3,0,11,9,12,5,10,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step292685 : Forces 13 101 13 [1,3,0,11,9,0,5,10,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step202197 : Forces 13 101 12 [1,3,0,11,9,0,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step292682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292683⟩, True.intro⟩, True.intro⟩, step292684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292686 : Forces 13 101 13 [1,3,0,0,9,11,5,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step292687 : Forces 13 101 13 [1,3,12,0,9,11,5,10,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step371346 : Forces 13 101 14 [1,3,0,12,9,11,5,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371347 : Forces 13 101 14 [1,3,13,12,9,11,5,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step371348 : Forces 13 101 14 [1,3,0,12,9,11,5,10,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step292688 : Forces 13 101 13 [1,3,0,12,9,11,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step371346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292689 : Forces 13 101 13 [1,3,0,0,9,11,5,10,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step202198 : Forces 13 101 12 [1,3,0,0,9,11,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step292686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292687⟩, step292688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202199 : Forces 13 101 12 [1,3,0,0,9,0,5,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step127821 : Forces 13 101 11 [1,3,0,0,9,0,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step202195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202196⟩, step202197⟩, True.intro⟩, step202198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202200 : Forces 13 101 12 [1,3,0,0,9,0,5,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step202201 : Forces 13 101 12 [1,3,11,0,9,0,5,0,7,10,6,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e3c731458841842082102),(1,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step292690 : Forces 13 101 13 [1,3,0,11,9,0,5,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292691 : Forces 13 101 13 [1,3,12,11,9,0,5,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step292692 : Forces 13 101 13 [1,3,0,11,9,12,5,0,7,10,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step292693 : Forces 13 101 13 [1,3,0,11,9,0,5,12,7,10,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step202202 : Forces 13 101 12 [1,3,0,11,9,0,5,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step292690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292691⟩, True.intro⟩, True.intro⟩, step292692⟩, True.intro⟩, step292693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202203 : Forces 13 101 12 [1,3,0,0,9,11,5,0,7,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step202204 : Forces 13 101 12 [1,3,0,0,9,0,5,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step127822 : Forces 13 101 11 [1,3,0,0,9,0,5,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step202200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202201⟩, step202202⟩, True.intro⟩, step202203⟩, True.intro⟩, step202204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70270 : Forces 13 101 10 [1,3,0,0,9,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step127817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127818⟩, step127819⟩, True.intro⟩, step127820⟩, True.intro⟩, step127821⟩, True.intro⟩, step127822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127823 : Forces 13 101 11 [1,3,0,0,0,9,5,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step127824 : Forces 13 101 11 [1,3,10,0,0,9,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step202205 : Forces 13 101 12 [1,3,0,10,0,9,5,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step202206 : Forces 13 101 12 [1,3,11,10,0,9,5,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step292694 : Forces 13 101 13 [1,3,0,10,11,9,5,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step292695 : Forces 13 101 13 [1,3,12,10,11,9,5,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step371349 : Forces 13 101 14 [1,3,0,10,11,9,5,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371350 : Forces 13 101 14 [1,3,13,10,11,9,5,12,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step371351 : Forces 13 101 14 [1,3,0,10,11,9,5,12,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step292696 : Forces 13 101 13 [1,3,0,10,11,9,5,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step371349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292697 : Forces 13 101 13 [1,3,0,10,11,9,5,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step202207 : Forces 13 101 12 [1,3,0,10,11,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step292694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292696⟩, True.intro⟩, step292697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292698 : Forces 13 101 13 [1,3,0,10,0,9,5,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step292699 : Forces 13 101 13 [1,3,12,10,0,9,5,11,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step371352 : Forces 13 101 14 [1,3,0,10,12,9,5,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371353 : Forces 13 101 14 [1,3,13,10,12,9,5,11,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step371354 : Forces 13 101 14 [1,3,0,10,12,9,5,11,7,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step292700 : Forces 13 101 13 [1,3,0,10,12,9,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step371352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292701 : Forces 13 101 13 [1,3,0,10,0,9,5,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step202208 : Forces 13 101 12 [1,3,0,10,0,9,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step292698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292699⟩, True.intro⟩, step292700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292702 : Forces 13 101 13 [1,3,0,10,0,9,5,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step292703 : Forces 13 101 13 [1,3,12,10,0,9,5,0,7,11,6,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step292704 : Forces 13 101 13 [1,3,0,10,12,9,5,0,7,11,6,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step292705 : Forces 13 101 13 [1,3,0,10,0,9,5,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step202209 : Forces 13 101 12 [1,3,0,10,0,9,5,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step292702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292703⟩, True.intro⟩, step292704⟩, True.intro⟩, True.intro⟩, step292705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127825 : Forces 13 101 11 [1,3,0,10,0,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step202205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202206⟩, True.intro⟩, step202207⟩, True.intro⟩, True.intro⟩, step202208⟩, True.intro⟩, step202209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202210 : Forces 13 101 12 [1,3,0,0,10,9,5,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step202211 : Forces 13 101 12 [1,3,11,0,10,9,5,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step292706 : Forces 13 101 13 [1,3,0,11,10,9,5,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step371355 : Forces 13 101 14 [1,3,12,11,10,9,5,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step371356 : Forces 13 101 14 [1,3,12,11,10,9,5,13,7,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step371357 : Forces 13 101 14 [1,3,12,11,10,9,5,0,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step292707 : Forces 13 101 13 [1,3,12,11,10,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step371355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371356⟩, True.intro⟩, step371357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292708 : Forces 13 101 13 [1,3,0,11,10,9,5,12,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step292709 : Forces 13 101 13 [1,3,0,11,10,9,5,0,7,12,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step202212 : Forces 13 101 12 [1,3,0,11,10,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step292706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292708⟩, True.intro⟩, step292709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292710 : Forces 13 101 13 [1,3,0,0,10,9,5,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step292711 : Forces 13 101 13 [1,3,12,0,10,9,5,11,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step371358 : Forces 13 101 14 [1,3,0,12,10,9,5,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371359 : Forces 13 101 14 [1,3,13,12,10,9,5,11,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step371360 : Forces 13 101 14 [1,3,0,12,10,9,5,11,7,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step292712 : Forces 13 101 13 [1,3,0,12,10,9,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step371358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292713 : Forces 13 101 13 [1,3,0,0,10,9,5,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step202213 : Forces 13 101 12 [1,3,0,0,10,9,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step292710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292711⟩, step292712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202214 : Forces 13 101 12 [1,3,0,0,10,9,5,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step127826 : Forces 13 101 11 [1,3,0,0,10,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step202210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202211⟩, step202212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202213⟩, True.intro⟩, step202214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202215 : Forces 13 101 12 [1,3,0,0,0,9,5,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step202216 : Forces 13 101 12 [1,3,11,0,0,9,5,10,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step292714 : Forces 13 101 13 [1,3,0,11,0,9,5,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step292715 : Forces 13 101 13 [1,3,12,11,0,9,5,10,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step371361 : Forces 13 101 14 [1,3,0,11,12,9,5,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371362 : Forces 13 101 14 [1,3,13,11,12,9,5,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step371363 : Forces 13 101 14 [1,3,0,11,12,9,5,10,7,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step292716 : Forces 13 101 13 [1,3,0,11,12,9,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step371361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292717 : Forces 13 101 13 [1,3,0,11,0,9,5,10,7,12,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step202217 : Forces 13 101 12 [1,3,0,11,0,9,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step292714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292715⟩, True.intro⟩, step292716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292718 : Forces 13 101 13 [1,3,0,0,11,9,5,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step292719 : Forces 13 101 13 [1,3,12,0,11,9,5,10,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step371364 : Forces 13 101 14 [1,3,0,12,11,9,5,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371365 : Forces 13 101 14 [1,3,13,12,11,9,5,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step371366 : Forces 13 101 14 [1,3,0,12,11,9,5,10,7,13,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step292720 : Forces 13 101 13 [1,3,0,12,11,9,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step371364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292721 : Forces 13 101 13 [1,3,0,0,11,9,5,10,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step202218 : Forces 13 101 12 [1,3,0,0,11,9,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step292718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292719⟩, step292720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202219 : Forces 13 101 12 [1,3,0,0,0,9,5,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step127827 : Forces 13 101 11 [1,3,0,0,0,9,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step202215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202216⟩, step202217⟩, step202218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202220 : Forces 13 101 12 [1,3,0,0,0,9,5,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step202221 : Forces 13 101 12 [1,3,11,0,0,9,5,0,7,10,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step292722 : Forces 13 101 13 [1,3,0,11,0,9,5,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step292723 : Forces 13 101 13 [1,3,12,11,0,9,5,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step292724 : Forces 13 101 13 [1,3,0,11,12,9,5,0,7,10,6,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step292725 : Forces 13 101 13 [1,3,0,11,0,9,5,12,7,10,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step202222 : Forces 13 101 12 [1,3,0,11,0,9,5,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step292722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292723⟩, True.intro⟩, step292724⟩, True.intro⟩, True.intro⟩, step292725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202223 : Forces 13 101 12 [1,3,0,0,11,9,5,0,7,10,6,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step202224 : Forces 13 101 12 [1,3,0,0,0,9,5,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step127828 : Forces 13 101 11 [1,3,0,0,0,9,5,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step202220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202221⟩, step202222⟩, step202223⟩, True.intro⟩, True.intro⟩, step202224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70271 : Forces 13 101 10 [1,3,0,0,0,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step127823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127824⟩, step127825⟩, step127826⟩, True.intro⟩, True.intro⟩, step127827⟩, True.intro⟩, step127828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127829 : Forces 13 101 11 [1,3,0,0,0,0,5,9,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step127830 : Forces 13 101 11 [1,3,10,0,0,0,5,9,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step202225 : Forces 13 101 12 [1,3,0,10,0,0,5,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step202226 : Forces 13 101 12 [1,3,11,10,0,0,5,9,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step202227 : Forces 13 101 12 [1,3,0,10,11,0,5,9,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step202228 : Forces 13 101 12 [1,3,0,10,0,11,5,9,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step202229 : Forces 13 101 12 [1,3,0,10,0,0,5,9,7,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step127831 : Forces 13 101 11 [1,3,0,10,0,0,5,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step202225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202226⟩, True.intro⟩, step202227⟩, step202228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202230 : Forces 13 101 12 [1,3,0,0,10,0,5,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step202231 : Forces 13 101 12 [1,3,11,0,10,0,5,9,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step202232 : Forces 13 101 12 [1,3,0,11,10,0,5,9,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step202233 : Forces 13 101 12 [1,3,0,0,10,11,5,9,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step202234 : Forces 13 101 12 [1,3,0,0,10,0,5,9,7,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step127832 : Forces 13 101 11 [1,3,0,0,10,0,5,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step202230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202231⟩, step202232⟩, True.intro⟩, step202233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202235 : Forces 13 101 12 [1,3,0,0,0,10,5,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step202236 : Forces 13 101 12 [1,3,11,0,0,10,5,9,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step292726 : Forces 13 101 13 [1,3,0,11,0,10,5,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step292727 : Forces 13 101 13 [1,3,12,11,0,10,5,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step371367 : Forces 13 101 14 [1,3,0,11,12,10,5,9,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step371368 : Forces 13 101 14 [1,3,13,11,12,10,5,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step371369 : Forces 13 101 14 [1,3,0,11,12,10,5,9,7,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step292728 : Forces 13 101 13 [1,3,0,11,12,10,5,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step371367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292729 : Forces 13 101 13 [1,3,0,11,0,10,5,9,7,12,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step202237 : Forces 13 101 12 [1,3,0,11,0,10,5,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step292726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292727⟩, True.intro⟩, step292728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202238 : Forces 13 101 12 [1,3,0,0,11,10,5,9,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step202239 : Forces 13 101 12 [1,3,0,0,0,10,5,9,7,11,6,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step127833 : Forces 13 101 11 [1,3,0,0,0,10,5,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step202235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202236⟩, step202237⟩, step202238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127834 : Forces 13 101 11 [1,3,0,0,0,0,5,9,7,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step70272 : Forces 13 101 10 [1,3,0,0,0,0,5,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step127829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127830⟩, step127831⟩, step127832⟩, step127833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127834⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
