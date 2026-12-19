import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step66743 : Forces 13 101 10 [1,6,0,0,0,0,8,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step122210 : Forces 13 101 11 [1,6,9,0,0,0,8,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step195298 : Forces 13 101 12 [1,6,9,10,0,0,8,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step284277 : Forces 13 101 13 [1,6,9,10,11,0,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step366225 : Forces 13 101 14 [1,6,9,10,11,12,8,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366226 : Forces 13 101 14 [1,6,9,10,11,12,8,13,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step366227 : Forces 13 101 14 [1,6,9,10,11,12,8,0,4,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step284278 : Forces 13 101 13 [1,6,9,10,11,12,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366226⟩, True.intro⟩, step366227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284279 : Forces 13 101 13 [1,6,9,10,11,0,8,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step284280 : Forces 13 101 13 [1,6,9,10,11,0,8,0,4,12,2,3] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step195299 : Forces 13 101 12 [1,6,9,10,11,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284278⟩, True.intro⟩, step284279⟩, True.intro⟩, step284280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195300 : Forces 13 101 12 [1,6,9,10,0,11,8,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step195301 : Forces 13 101 12 [1,6,9,10,0,0,8,11,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step195302 : Forces 13 101 12 [1,6,9,10,0,0,8,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122211 : Forces 13 101 11 [1,6,9,10,0,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195299⟩, step195300⟩, True.intro⟩, step195301⟩, True.intro⟩, step195302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195303 : Forces 13 101 12 [1,6,9,0,10,0,8,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step284281 : Forces 13 101 13 [1,6,9,11,10,0,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step284282 : Forces 13 101 13 [1,6,9,11,10,12,8,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step284283 : Forces 13 101 13 [1,6,9,11,10,0,8,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step284284 : Forces 13 101 13 [1,6,9,11,10,0,8,0,4,12,2,3] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step195304 : Forces 13 101 12 [1,6,9,11,10,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284282⟩, True.intro⟩, step284283⟩, True.intro⟩, step284284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284285 : Forces 13 101 13 [1,6,9,0,10,11,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284286 : Forces 13 101 13 [1,6,9,12,10,11,8,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step284287 : Forces 13 101 13 [1,6,9,0,10,11,8,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step284288 : Forces 13 101 13 [1,6,9,0,10,11,8,0,4,12,2,3] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step195305 : Forces 13 101 12 [1,6,9,0,10,11,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284287⟩, True.intro⟩, step284288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195306 : Forces 13 101 12 [1,6,9,0,10,0,8,11,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step195307 : Forces 13 101 12 [1,6,9,0,10,0,8,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122212 : Forces 13 101 11 [1,6,9,0,10,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195304⟩, True.intro⟩, step195305⟩, True.intro⟩, step195306⟩, True.intro⟩, step195307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195308 : Forces 13 101 12 [1,6,9,0,0,10,8,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step284289 : Forces 13 101 13 [1,6,9,11,0,10,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step366228 : Forces 13 101 14 [1,6,9,11,12,10,8,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step412780 : Forces 13 101 15 [1,6,9,11,12,10,8,13,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step412781 : Forces 13 101 15 [1,6,9,11,12,10,8,13,4,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step366229 : Forces 13 101 14 [1,6,9,11,12,10,8,13,4,0,2,3] [] Required := by
  refine splitGap ?_ step412780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366230 : Forces 13 101 14 [1,6,9,11,12,10,8,0,4,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step284290 : Forces 13 101 13 [1,6,9,11,12,10,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366229⟩, True.intro⟩, step366230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284291 : Forces 13 101 13 [1,6,9,11,0,10,8,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step284292 : Forces 13 101 13 [1,6,9,11,0,10,8,0,4,12,2,3] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step195309 : Forces 13 101 12 [1,6,9,11,0,10,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284290⟩, True.intro⟩, True.intro⟩, step284291⟩, True.intro⟩, step284292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284293 : Forces 13 101 13 [1,6,9,0,11,10,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284294 : Forces 13 101 13 [1,6,9,12,11,10,8,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step284295 : Forces 13 101 13 [1,6,9,0,11,10,8,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step284296 : Forces 13 101 13 [1,6,9,0,11,10,8,0,4,12,2,3] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step195310 : Forces 13 101 12 [1,6,9,0,11,10,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284295⟩, True.intro⟩, step284296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195311 : Forces 13 101 12 [1,6,9,0,0,10,8,11,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step195312 : Forces 13 101 12 [1,6,9,0,0,10,8,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122213 : Forces 13 101 11 [1,6,9,0,0,10,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195309⟩, step195310⟩, True.intro⟩, True.intro⟩, step195311⟩, True.intro⟩, step195312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195313 : Forces 13 101 12 [1,6,9,0,0,0,8,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step284297 : Forces 13 101 13 [1,6,9,11,0,0,8,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step366231 : Forces 13 101 14 [1,6,9,11,12,0,8,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step449597 : Forces 13 101 18 [1,6,9,11,12,13,8,10,4,0,2,3] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449598 : Forces 13 101 18 [1,6,9,11,12,13,8,10,4,17,2,3] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step445816 : Forces 13 101 17 [1,6,9,11,12,13,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step449597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436100 : Forces 13 101 16 [1,6,9,11,12,13,8,10,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step445816
  decide +kernel

theorem step412782 : Forces 13 101 15 [1,6,9,11,12,13,8,10,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step436100
  decide +kernel

theorem step366232 : Forces 13 101 14 [1,6,9,11,12,13,8,10,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step412782
  decide +kernel

theorem step366233 : Forces 13 101 14 [1,6,9,11,12,0,8,10,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step284298 : Forces 13 101 13 [1,6,9,11,12,0,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284299 : Forces 13 101 13 [1,6,9,11,0,12,8,10,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step284300 : Forces 13 101 13 [1,6,9,11,0,0,8,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195314 : Forces 13 101 12 [1,6,9,11,0,0,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284298⟩, step284299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284301 : Forces 13 101 13 [1,6,9,0,11,0,8,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step366234 : Forces 13 101 14 [1,6,9,12,11,0,8,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step366235 : Forces 13 101 14 [1,6,9,12,11,13,8,10,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step366236 : Forces 13 101 14 [1,6,9,12,11,0,8,10,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step284302 : Forces 13 101 13 [1,6,9,12,11,0,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366237 : Forces 13 101 14 [1,6,9,0,11,12,8,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366238 : Forces 13 101 14 [1,6,9,13,11,12,8,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step366239 : Forces 13 101 14 [1,6,9,0,11,12,8,10,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step284303 : Forces 13 101 13 [1,6,9,0,11,12,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284304 : Forces 13 101 13 [1,6,9,0,11,0,8,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195315 : Forces 13 101 12 [1,6,9,0,11,0,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284302⟩, True.intro⟩, step284303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284305 : Forces 13 101 13 [1,6,9,0,0,11,8,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step366240 : Forces 13 101 14 [1,6,9,12,0,11,8,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step449599 : Forces 13 101 18 [1,6,9,12,13,11,8,10,4,0,2,3] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449600 : Forces 13 101 18 [1,6,9,12,13,11,8,10,4,17,2,3] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step445817 : Forces 13 101 17 [1,6,9,12,13,11,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step449599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436101 : Forces 13 101 16 [1,6,9,12,13,11,8,10,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step445817
  decide +kernel

theorem step412783 : Forces 13 101 15 [1,6,9,12,13,11,8,10,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step436101
  decide +kernel

theorem step366241 : Forces 13 101 14 [1,6,9,12,13,11,8,10,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step412783
  decide +kernel

theorem step366242 : Forces 13 101 14 [1,6,9,12,0,11,8,10,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step284306 : Forces 13 101 13 [1,6,9,12,0,11,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366243 : Forces 13 101 14 [1,6,9,0,12,11,8,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366244 : Forces 13 101 14 [1,6,9,13,12,11,8,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step366245 : Forces 13 101 14 [1,6,9,0,12,11,8,10,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step284307 : Forces 13 101 13 [1,6,9,0,12,11,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284308 : Forces 13 101 13 [1,6,9,0,0,11,8,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195316 : Forces 13 101 12 [1,6,9,0,0,11,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284306⟩, step284307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195317 : Forces 13 101 12 [1,6,9,0,0,0,8,10,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122214 : Forces 13 101 11 [1,6,9,0,0,0,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195314⟩, step195315⟩, step195316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122215 : Forces 13 101 11 [1,6,9,0,0,0,8,0,4,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step66744 : Forces 13 101 10 [1,6,9,0,0,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122211⟩, step122212⟩, step122213⟩, True.intro⟩, step122214⟩, True.intro⟩, step122215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122216 : Forces 13 101 11 [1,6,0,9,0,0,8,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step195318 : Forces 13 101 12 [1,6,10,9,0,0,8,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step284309 : Forces 13 101 13 [1,6,10,9,11,0,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step284310 : Forces 13 101 13 [1,6,10,9,11,12,8,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step284311 : Forces 13 101 13 [1,6,10,9,11,0,8,12,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step284312 : Forces 13 101 13 [1,6,10,9,11,0,8,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195319 : Forces 13 101 12 [1,6,10,9,11,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284310⟩, True.intro⟩, step284311⟩, True.intro⟩, step284312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195320 : Forces 13 101 12 [1,6,10,9,0,11,8,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step195321 : Forces 13 101 12 [1,6,10,9,0,0,8,11,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step195322 : Forces 13 101 12 [1,6,10,9,0,0,8,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122217 : Forces 13 101 11 [1,6,10,9,0,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195319⟩, step195320⟩, True.intro⟩, step195321⟩, True.intro⟩, step195322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195323 : Forces 13 101 12 [1,6,0,9,10,0,8,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step284313 : Forces 13 101 13 [1,6,11,9,10,0,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step284314 : Forces 13 101 13 [1,6,11,9,10,12,8,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step284315 : Forces 13 101 13 [1,6,11,9,10,0,8,12,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step284316 : Forces 13 101 13 [1,6,11,9,10,0,8,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195324 : Forces 13 101 12 [1,6,11,9,10,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284314⟩, True.intro⟩, step284315⟩, True.intro⟩, step284316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195325 : Forces 13 101 12 [1,6,0,9,10,11,8,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step195326 : Forces 13 101 12 [1,6,0,9,10,0,8,11,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step195327 : Forces 13 101 12 [1,6,0,9,10,0,8,0,4,11,2,3] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step122218 : Forces 13 101 11 [1,6,0,9,10,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195324⟩, True.intro⟩, True.intro⟩, step195325⟩, True.intro⟩, step195326⟩, True.intro⟩, step195327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195328 : Forces 13 101 12 [1,6,0,9,0,10,8,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step195329 : Forces 13 101 12 [1,6,11,9,0,10,8,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step284317 : Forces 13 101 13 [1,6,0,9,11,10,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284318 : Forces 13 101 13 [1,6,12,9,11,10,8,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step284319 : Forces 13 101 13 [1,6,0,9,11,10,8,12,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step284320 : Forces 13 101 13 [1,6,0,9,11,10,8,0,4,12,2,3] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step195330 : Forces 13 101 12 [1,6,0,9,11,10,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284319⟩, True.intro⟩, step284320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284321 : Forces 13 101 13 [1,6,0,9,0,10,8,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284322 : Forces 13 101 13 [1,6,12,9,0,10,8,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step366246 : Forces 13 101 14 [1,6,0,9,12,10,8,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366247 : Forces 13 101 14 [1,6,13,9,12,10,8,11,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step366248 : Forces 13 101 14 [1,6,0,9,12,10,8,11,4,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step284323 : Forces 13 101 13 [1,6,0,9,12,10,8,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284324 : Forces 13 101 13 [1,6,0,9,0,10,8,11,4,12,2,3] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step195331 : Forces 13 101 12 [1,6,0,9,0,10,8,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284322⟩, True.intro⟩, step284323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195332 : Forces 13 101 12 [1,6,0,9,0,10,8,0,4,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e294824318818c2)] ?_
  decide +kernel

theorem step122219 : Forces 13 101 11 [1,6,0,9,0,10,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195329⟩, True.intro⟩, step195330⟩, True.intro⟩, True.intro⟩, step195331⟩, True.intro⟩, step195332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195333 : Forces 13 101 12 [1,6,0,9,0,0,8,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step195334 : Forces 13 101 12 [1,6,11,9,0,0,8,10,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step284325 : Forces 13 101 13 [1,6,0,9,11,0,8,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step284326 : Forces 13 101 13 [1,6,12,9,11,0,8,10,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step284327 : Forces 13 101 13 [1,6,0,9,11,12,8,10,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step284328 : Forces 13 101 13 [1,6,0,9,11,0,8,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195335 : Forces 13 101 12 [1,6,0,9,11,0,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284326⟩, True.intro⟩, True.intro⟩, step284327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284329 : Forces 13 101 13 [1,6,0,9,0,11,8,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284330 : Forces 13 101 13 [1,6,12,9,0,11,8,10,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step366249 : Forces 13 101 14 [1,6,0,9,12,11,8,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366250 : Forces 13 101 14 [1,6,13,9,12,11,8,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step366251 : Forces 13 101 14 [1,6,0,9,12,11,8,10,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step284331 : Forces 13 101 13 [1,6,0,9,12,11,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284332 : Forces 13 101 13 [1,6,0,9,0,11,8,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195336 : Forces 13 101 12 [1,6,0,9,0,11,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284330⟩, True.intro⟩, step284331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195337 : Forces 13 101 12 [1,6,0,9,0,0,8,10,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step122220 : Forces 13 101 11 [1,6,0,9,0,0,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195334⟩, True.intro⟩, step195335⟩, step195336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122221 : Forces 13 101 11 [1,6,0,9,0,0,8,0,4,10,2,3] [] Required := by
  refine priced 8 [(1,p 0x4c941c79e314824318818c2),(1,p 0x4c941c79a294824318818c2)] ?_
  decide +kernel

theorem step66745 : Forces 13 101 10 [1,6,0,9,0,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122217⟩, True.intro⟩, step122218⟩, step122219⟩, True.intro⟩, step122220⟩, True.intro⟩, step122221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122222 : Forces 13 101 11 [1,6,0,0,9,0,8,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step195338 : Forces 13 101 12 [1,6,10,0,9,0,8,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step284333 : Forces 13 101 13 [1,6,10,11,9,0,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step284334 : Forces 13 101 13 [1,6,10,11,9,12,8,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step284335 : Forces 13 101 13 [1,6,10,11,9,0,8,12,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step284336 : Forces 13 101 13 [1,6,10,11,9,0,8,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195339 : Forces 13 101 12 [1,6,10,11,9,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284334⟩, True.intro⟩, step284335⟩, True.intro⟩, step284336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284337 : Forces 13 101 13 [1,6,10,0,9,11,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284338 : Forces 13 101 13 [1,6,10,12,9,11,8,0,4,0,2,3] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step284339 : Forces 13 101 13 [1,6,10,0,9,11,8,12,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step284340 : Forces 13 101 13 [1,6,10,0,9,11,8,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195340 : Forces 13 101 12 [1,6,10,0,9,11,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284339⟩, True.intro⟩, step284340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284341 : Forces 13 101 13 [1,6,10,0,9,0,8,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step366252 : Forces 13 101 14 [1,6,10,12,9,0,8,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step366253 : Forces 13 101 14 [1,6,10,12,9,13,8,11,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step366254 : Forces 13 101 14 [1,6,10,12,9,0,8,11,4,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step284342 : Forces 13 101 13 [1,6,10,12,9,0,8,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366255 : Forces 13 101 14 [1,6,10,0,9,12,8,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366256 : Forces 13 101 14 [1,6,10,13,9,12,8,11,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step366257 : Forces 13 101 14 [1,6,10,0,9,12,8,11,4,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step284343 : Forces 13 101 13 [1,6,10,0,9,12,8,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284344 : Forces 13 101 13 [1,6,10,0,9,0,8,11,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195341 : Forces 13 101 12 [1,6,10,0,9,0,8,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284342⟩, True.intro⟩, step284343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195342 : Forces 13 101 12 [1,6,10,0,9,0,8,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122223 : Forces 13 101 11 [1,6,10,0,9,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195339⟩, True.intro⟩, step195340⟩, True.intro⟩, step195341⟩, True.intro⟩, step195342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195343 : Forces 13 101 12 [1,6,0,10,9,0,8,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step284345 : Forces 13 101 13 [1,6,11,10,9,0,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step284346 : Forces 13 101 13 [1,6,11,10,9,12,8,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step366258 : Forces 13 101 14 [1,6,11,10,9,0,8,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step366259 : Forces 13 101 14 [1,6,11,10,9,13,8,12,4,0,2,3] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step366260 : Forces 13 101 14 [1,6,11,10,9,0,8,12,4,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step284347 : Forces 13 101 13 [1,6,11,10,9,0,8,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284348 : Forces 13 101 13 [1,6,11,10,9,0,8,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195344 : Forces 13 101 12 [1,6,11,10,9,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284346⟩, True.intro⟩, step284347⟩, True.intro⟩, step284348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195345 : Forces 13 101 12 [1,6,0,10,9,11,8,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step195346 : Forces 13 101 12 [1,6,0,10,9,0,8,11,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step195347 : Forces 13 101 12 [1,6,0,10,9,0,8,0,4,11,2,3] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step122224 : Forces 13 101 11 [1,6,0,10,9,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195344⟩, True.intro⟩, True.intro⟩, step195345⟩, True.intro⟩, step195346⟩, True.intro⟩, step195347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195348 : Forces 13 101 12 [1,6,0,0,9,10,8,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step195349 : Forces 13 101 12 [1,6,11,0,9,10,8,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step284349 : Forces 13 101 13 [1,6,0,11,9,10,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284350 : Forces 13 101 13 [1,6,12,11,9,10,8,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step284351 : Forces 13 101 13 [1,6,0,11,9,10,8,12,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step284352 : Forces 13 101 13 [1,6,0,11,9,10,8,0,4,12,2,3] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step195350 : Forces 13 101 12 [1,6,0,11,9,10,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284351⟩, True.intro⟩, step284352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195351 : Forces 13 101 12 [1,6,0,0,9,10,8,11,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step195352 : Forces 13 101 12 [1,6,0,0,9,10,8,0,4,11,2,3] [] Required := by
  refine priced 4 [(1,p 0xa90838d24318818c2)] ?_
  decide +kernel

theorem step122225 : Forces 13 101 11 [1,6,0,0,9,10,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195349⟩, step195350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195351⟩, True.intro⟩, step195352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195353 : Forces 13 101 12 [1,6,0,0,9,0,8,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step195354 : Forces 13 101 12 [1,6,11,0,9,0,8,10,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step284353 : Forces 13 101 13 [1,6,0,11,9,0,8,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step284354 : Forces 13 101 13 [1,6,12,11,9,0,8,10,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step284355 : Forces 13 101 13 [1,6,0,11,9,12,8,10,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step284356 : Forces 13 101 13 [1,6,0,11,9,0,8,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195355 : Forces 13 101 12 [1,6,0,11,9,0,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284354⟩, True.intro⟩, True.intro⟩, step284355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284357 : Forces 13 101 13 [1,6,0,0,9,11,8,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step284358 : Forces 13 101 13 [1,6,12,0,9,11,8,10,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step366261 : Forces 13 101 14 [1,6,0,12,9,11,8,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366262 : Forces 13 101 14 [1,6,13,12,9,11,8,10,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step366263 : Forces 13 101 14 [1,6,0,12,9,11,8,10,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step284359 : Forces 13 101 13 [1,6,0,12,9,11,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284360 : Forces 13 101 13 [1,6,0,0,9,11,8,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195356 : Forces 13 101 12 [1,6,0,0,9,11,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284358⟩, step284359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195357 : Forces 13 101 12 [1,6,0,0,9,0,8,10,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step122226 : Forces 13 101 11 [1,6,0,0,9,0,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195354⟩, step195355⟩, True.intro⟩, step195356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122227 : Forces 13 101 11 [1,6,0,0,9,0,8,0,4,10,2,3] [] Required := by
  refine priced 10002 [(417,p 0x64c41c890628f2c518828c2),(1250,p 0x4c841c78e628b24318818c2),(416,p 0x4c841c78e628b1c318818c2),(1250,p 0x2108)] ?_
  decide +kernel

theorem step66746 : Forces 13 101 10 [1,6,0,0,9,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122223⟩, step122224⟩, True.intro⟩, step122225⟩, True.intro⟩, step122226⟩, True.intro⟩, step122227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122228 : Forces 13 101 11 [1,6,0,0,0,9,8,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step122229 : Forces 13 101 11 [1,6,10,0,0,9,8,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step195358 : Forces 13 101 12 [1,6,0,10,0,9,8,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step195359 : Forces 13 101 12 [1,6,11,10,0,9,8,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step284361 : Forces 13 101 13 [1,6,0,10,11,9,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284362 : Forces 13 101 13 [1,6,12,10,11,9,8,0,4,0,2,3] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step284363 : Forces 13 101 13 [1,6,0,10,11,9,8,12,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step284364 : Forces 13 101 13 [1,6,0,10,11,9,8,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195360 : Forces 13 101 12 [1,6,0,10,11,9,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284363⟩, True.intro⟩, step284364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284365 : Forces 13 101 13 [1,6,0,10,0,9,8,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284366 : Forces 13 101 13 [1,6,12,10,0,9,8,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step366264 : Forces 13 101 14 [1,6,0,10,12,9,8,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366265 : Forces 13 101 14 [1,6,13,10,12,9,8,11,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step366266 : Forces 13 101 14 [1,6,0,10,12,9,8,11,4,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step284367 : Forces 13 101 13 [1,6,0,10,12,9,8,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284368 : Forces 13 101 13 [1,6,0,10,0,9,8,11,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195361 : Forces 13 101 12 [1,6,0,10,0,9,8,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284366⟩, True.intro⟩, step284367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195362 : Forces 13 101 12 [1,6,0,10,0,9,8,0,4,11,2,3] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step122230 : Forces 13 101 11 [1,6,0,10,0,9,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195359⟩, True.intro⟩, step195360⟩, True.intro⟩, True.intro⟩, step195361⟩, True.intro⟩, step195362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195363 : Forces 13 101 12 [1,6,0,0,10,9,8,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step195364 : Forces 13 101 12 [1,6,11,0,10,9,8,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step284369 : Forces 13 101 13 [1,6,0,11,10,9,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284370 : Forces 13 101 13 [1,6,12,11,10,9,8,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step366267 : Forces 13 101 14 [1,6,0,11,10,9,8,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366268 : Forces 13 101 14 [1,6,13,11,10,9,8,12,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step366269 : Forces 13 101 14 [1,6,0,11,10,9,8,12,4,13,2,3] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step284371 : Forces 13 101 13 [1,6,0,11,10,9,8,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284372 : Forces 13 101 13 [1,6,0,11,10,9,8,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195365 : Forces 13 101 12 [1,6,0,11,10,9,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284371⟩, True.intro⟩, step284372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195366 : Forces 13 101 12 [1,6,0,0,10,9,8,11,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step195367 : Forces 13 101 12 [1,6,0,0,10,9,8,0,4,11,2,3] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step122231 : Forces 13 101 11 [1,6,0,0,10,9,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195364⟩, step195365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195366⟩, True.intro⟩, step195367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195368 : Forces 13 101 12 [1,6,0,0,0,9,8,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step195369 : Forces 13 101 12 [1,6,11,0,0,9,8,10,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step284373 : Forces 13 101 13 [1,6,0,11,0,9,8,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284374 : Forces 13 101 13 [1,6,12,11,0,9,8,10,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step366270 : Forces 13 101 14 [1,6,0,11,12,9,8,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366271 : Forces 13 101 14 [1,6,13,11,12,9,8,10,4,0,2,3] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step366272 : Forces 13 101 14 [1,6,0,11,12,9,8,10,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step284375 : Forces 13 101 13 [1,6,0,11,12,9,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284376 : Forces 13 101 13 [1,6,0,11,0,9,8,10,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195370 : Forces 13 101 12 [1,6,0,11,0,9,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284374⟩, True.intro⟩, step284375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284377 : Forces 13 101 13 [1,6,0,0,11,9,8,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step284378 : Forces 13 101 13 [1,6,12,0,11,9,8,10,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step366273 : Forces 13 101 14 [1,6,0,12,11,9,8,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366274 : Forces 13 101 14 [1,6,13,12,11,9,8,10,4,0,2,3] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step366275 : Forces 13 101 14 [1,6,0,12,11,9,8,10,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step284379 : Forces 13 101 13 [1,6,0,12,11,9,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284380 : Forces 13 101 13 [1,6,0,0,11,9,8,10,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195371 : Forces 13 101 12 [1,6,0,0,11,9,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284378⟩, step284379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195372 : Forces 13 101 12 [1,6,0,0,0,9,8,10,4,11,2,3] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step122232 : Forces 13 101 11 [1,6,0,0,0,9,8,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195369⟩, step195370⟩, step195371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122233 : Forces 13 101 11 [1,6,0,0,0,9,8,0,4,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step66747 : Forces 13 101 10 [1,6,0,0,0,9,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122229⟩, step122230⟩, step122231⟩, True.intro⟩, True.intro⟩, step122232⟩, True.intro⟩, step122233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122234 : Forces 13 101 11 [1,6,0,0,0,0,8,9,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step122235 : Forces 13 101 11 [1,6,10,0,0,0,8,9,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step195373 : Forces 13 101 12 [1,6,0,10,0,0,8,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step195374 : Forces 13 101 12 [1,6,11,10,0,0,8,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step195375 : Forces 13 101 12 [1,6,0,10,11,0,8,9,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step284381 : Forces 13 101 13 [1,6,0,10,0,11,8,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284382 : Forces 13 101 13 [1,6,12,10,0,11,8,9,4,0,2,3] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step412784 : Forces 13 101 15 [1,6,0,10,12,11,8,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412785 : Forces 13 101 15 [1,6,14,10,12,11,8,9,4,0,2,3] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step412786 : Forces 13 101 15 [1,6,0,10,12,11,8,9,4,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step366276 : Forces 13 101 14 [1,6,0,10,12,11,8,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284383 : Forces 13 101 13 [1,6,0,10,12,11,8,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366276
  decide +kernel

theorem step284384 : Forces 13 101 13 [1,6,0,10,0,11,8,9,4,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step195376 : Forces 13 101 12 [1,6,0,10,0,11,8,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284382⟩, True.intro⟩, step284383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195377 : Forces 13 101 12 [1,6,0,10,0,0,8,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122236 : Forces 13 101 11 [1,6,0,10,0,0,8,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195374⟩, True.intro⟩, step195375⟩, step195376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195378 : Forces 13 101 12 [1,6,0,0,10,0,8,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step195379 : Forces 13 101 12 [1,6,11,0,10,0,8,9,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step195380 : Forces 13 101 12 [1,6,0,11,10,0,8,9,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step195381 : Forces 13 101 12 [1,6,0,0,10,11,8,9,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step195382 : Forces 13 101 12 [1,6,0,0,10,0,8,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122237 : Forces 13 101 11 [1,6,0,0,10,0,8,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195379⟩, step195380⟩, True.intro⟩, step195381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195383 : Forces 13 101 12 [1,6,0,0,0,10,8,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step195384 : Forces 13 101 12 [1,6,11,0,0,10,8,9,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step284385 : Forces 13 101 13 [1,6,0,11,0,10,8,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step284386 : Forces 13 101 13 [1,6,12,11,0,10,8,9,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step412787 : Forces 13 101 15 [1,6,0,11,12,10,8,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412788 : Forces 13 101 15 [1,6,14,11,12,10,8,9,4,0,2,3] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step412789 : Forces 13 101 15 [1,6,0,11,12,10,8,9,4,14,2,3] [] Required := by
  refine collision 3 5 8 12 23 ?_
  decide +kernel

theorem step366277 : Forces 13 101 14 [1,6,0,11,12,10,8,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284387 : Forces 13 101 13 [1,6,0,11,12,10,8,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366277
  decide +kernel

theorem step284388 : Forces 13 101 13 [1,6,0,11,0,10,8,9,4,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step195385 : Forces 13 101 12 [1,6,0,11,0,10,8,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284386⟩, True.intro⟩, step284387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195386 : Forces 13 101 12 [1,6,0,0,11,10,8,9,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step195387 : Forces 13 101 12 [1,6,0,0,0,10,8,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122238 : Forces 13 101 11 [1,6,0,0,0,10,8,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195384⟩, step195385⟩, step195386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122239 : Forces 13 101 11 [1,6,0,0,0,0,8,9,4,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step66748 : Forces 13 101 10 [1,6,0,0,0,0,8,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step122234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122235⟩, step122236⟩, step122237⟩, step122238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66749 : Forces 13 101 10 [1,6,0,0,0,0,8,0,4,9,2,3] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step31520 : Forces 13 101 9 [1,6,0,0,0,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66744⟩, step66745⟩, step66746⟩, step66747⟩, True.intro⟩, step66748⟩, True.intro⟩, step66749⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
