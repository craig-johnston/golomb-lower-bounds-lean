import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89982 : Forces 13 101 10 [1,6,0,0,0,0,8,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step152985 : Forces 13 101 11 [1,6,9,0,0,0,8,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step234081 : Forces 13 101 12 [1,6,9,10,0,0,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step329374 : Forces 13 101 13 [1,6,9,10,11,0,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step394680 : Forces 13 101 14 [1,6,9,10,11,12,8,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step394681 : Forces 13 101 14 [1,6,9,10,11,12,8,13,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step394682 : Forces 13 101 14 [1,6,9,10,11,12,8,0,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step329375 : Forces 13 101 13 [1,6,9,10,11,12,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394681⟩, True.intro⟩, step394682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329376 : Forces 13 101 13 [1,6,9,10,11,0,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329377 : Forces 13 101 13 [1,6,9,10,11,0,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234082 : Forces 13 101 12 [1,6,9,10,11,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329375⟩, True.intro⟩, step329376⟩, True.intro⟩, step329377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234083 : Forces 13 101 12 [1,6,9,10,0,11,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step234084 : Forces 13 101 12 [1,6,9,10,0,0,8,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step234085 : Forces 13 101 12 [1,6,9,10,0,0,8,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152986 : Forces 13 101 11 [1,6,9,10,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234082⟩, step234083⟩, True.intro⟩, step234084⟩, True.intro⟩, step234085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234086 : Forces 13 101 12 [1,6,9,0,10,0,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step329378 : Forces 13 101 13 [1,6,9,11,10,0,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step329379 : Forces 13 101 13 [1,6,9,11,10,12,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step329380 : Forces 13 101 13 [1,6,9,11,10,0,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329381 : Forces 13 101 13 [1,6,9,11,10,0,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234087 : Forces 13 101 12 [1,6,9,11,10,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329379⟩, True.intro⟩, step329380⟩, True.intro⟩, step329381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329382 : Forces 13 101 13 [1,6,9,0,10,11,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step329383 : Forces 13 101 13 [1,6,9,12,10,11,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step329384 : Forces 13 101 13 [1,6,9,0,10,11,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329385 : Forces 13 101 13 [1,6,9,0,10,11,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234088 : Forces 13 101 12 [1,6,9,0,10,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329384⟩, True.intro⟩, step329385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234089 : Forces 13 101 12 [1,6,9,0,10,0,8,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step234090 : Forces 13 101 12 [1,6,9,0,10,0,8,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152987 : Forces 13 101 11 [1,6,9,0,10,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234087⟩, True.intro⟩, step234088⟩, True.intro⟩, step234089⟩, True.intro⟩, step234090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234091 : Forces 13 101 12 [1,6,9,0,0,10,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step329386 : Forces 13 101 13 [1,6,9,11,0,10,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step394683 : Forces 13 101 14 [1,6,9,11,12,10,8,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step428467 : Forces 13 101 15 [1,6,9,11,12,10,8,13,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step428468 : Forces 13 101 15 [1,6,9,11,12,10,8,13,4,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step394684 : Forces 13 101 14 [1,6,9,11,12,10,8,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step428467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394685 : Forces 13 101 14 [1,6,9,11,12,10,8,0,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step329387 : Forces 13 101 13 [1,6,9,11,12,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394684⟩, True.intro⟩, step394685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329388 : Forces 13 101 13 [1,6,9,11,0,10,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329389 : Forces 13 101 13 [1,6,9,11,0,10,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234092 : Forces 13 101 12 [1,6,9,11,0,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329387⟩, True.intro⟩, True.intro⟩, step329388⟩, True.intro⟩, step329389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329390 : Forces 13 101 13 [1,6,9,0,11,10,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step329391 : Forces 13 101 13 [1,6,9,12,11,10,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step329392 : Forces 13 101 13 [1,6,9,0,11,10,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329393 : Forces 13 101 13 [1,6,9,0,11,10,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234093 : Forces 13 101 12 [1,6,9,0,11,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329392⟩, True.intro⟩, step329393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234094 : Forces 13 101 12 [1,6,9,0,0,10,8,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step234095 : Forces 13 101 12 [1,6,9,0,0,10,8,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152988 : Forces 13 101 11 [1,6,9,0,0,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234092⟩, step234093⟩, True.intro⟩, True.intro⟩, step234094⟩, True.intro⟩, step234095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234096 : Forces 13 101 12 [1,6,9,0,0,0,8,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step329394 : Forces 13 101 13 [1,6,9,11,0,0,8,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step394686 : Forces 13 101 14 [1,6,9,11,12,0,8,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step450432 : Forces 13 101 18 [1,6,9,11,12,13,8,10,4,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450433 : Forces 13 101 18 [1,6,9,11,12,13,8,10,4,17,3,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step448870 : Forces 13 101 17 [1,6,9,11,12,13,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step450432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443050 : Forces 13 101 16 [1,6,9,11,12,13,8,10,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step448870
  decide +kernel

theorem step428469 : Forces 13 101 15 [1,6,9,11,12,13,8,10,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step443050
  decide +kernel

theorem step394687 : Forces 13 101 14 [1,6,9,11,12,13,8,10,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step428469
  decide +kernel

theorem step394688 : Forces 13 101 14 [1,6,9,11,12,0,8,10,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step329395 : Forces 13 101 13 [1,6,9,11,12,0,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329396 : Forces 13 101 13 [1,6,9,11,0,12,8,10,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step329397 : Forces 13 101 13 [1,6,9,11,0,0,8,10,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234097 : Forces 13 101 12 [1,6,9,11,0,0,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329395⟩, step329396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329398 : Forces 13 101 13 [1,6,9,0,11,0,8,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step394689 : Forces 13 101 14 [1,6,9,12,11,0,8,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step394690 : Forces 13 101 14 [1,6,9,12,11,13,8,10,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step394691 : Forces 13 101 14 [1,6,9,12,11,0,8,10,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step329399 : Forces 13 101 13 [1,6,9,12,11,0,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394692 : Forces 13 101 14 [1,6,9,0,11,12,8,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step394693 : Forces 13 101 14 [1,6,9,13,11,12,8,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step394694 : Forces 13 101 14 [1,6,9,0,11,12,8,10,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step329400 : Forces 13 101 13 [1,6,9,0,11,12,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329401 : Forces 13 101 13 [1,6,9,0,11,0,8,10,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234098 : Forces 13 101 12 [1,6,9,0,11,0,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329399⟩, True.intro⟩, step329400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329402 : Forces 13 101 13 [1,6,9,0,0,11,8,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step394695 : Forces 13 101 14 [1,6,9,12,0,11,8,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step450434 : Forces 13 101 18 [1,6,9,12,13,11,8,10,4,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450435 : Forces 13 101 18 [1,6,9,12,13,11,8,10,4,17,3,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step448871 : Forces 13 101 17 [1,6,9,12,13,11,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step450434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443051 : Forces 13 101 16 [1,6,9,12,13,11,8,10,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step448871
  decide +kernel

theorem step428470 : Forces 13 101 15 [1,6,9,12,13,11,8,10,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step443051
  decide +kernel

theorem step394696 : Forces 13 101 14 [1,6,9,12,13,11,8,10,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step428470
  decide +kernel

theorem step394697 : Forces 13 101 14 [1,6,9,12,0,11,8,10,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step329403 : Forces 13 101 13 [1,6,9,12,0,11,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394698 : Forces 13 101 14 [1,6,9,0,12,11,8,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step394699 : Forces 13 101 14 [1,6,9,13,12,11,8,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step394700 : Forces 13 101 14 [1,6,9,0,12,11,8,10,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step329404 : Forces 13 101 13 [1,6,9,0,12,11,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329405 : Forces 13 101 13 [1,6,9,0,0,11,8,10,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step234099 : Forces 13 101 12 [1,6,9,0,0,11,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329403⟩, step329404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234100 : Forces 13 101 12 [1,6,9,0,0,0,8,10,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152989 : Forces 13 101 11 [1,6,9,0,0,0,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234097⟩, step234098⟩, step234099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152990 : Forces 13 101 11 [1,6,9,0,0,0,8,0,4,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step89983 : Forces 13 101 10 [1,6,9,0,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step152985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152986⟩, step152987⟩, step152988⟩, True.intro⟩, step152989⟩, True.intro⟩, step152990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152991 : Forces 13 101 11 [1,6,0,9,0,0,8,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step234101 : Forces 13 101 12 [1,6,10,9,0,0,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step329406 : Forces 13 101 13 [1,6,10,9,11,0,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step329407 : Forces 13 101 13 [1,6,10,9,11,12,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step329408 : Forces 13 101 13 [1,6,10,9,11,0,8,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step329409 : Forces 13 101 13 [1,6,10,9,11,0,8,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234102 : Forces 13 101 12 [1,6,10,9,11,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329407⟩, True.intro⟩, step329408⟩, True.intro⟩, step329409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234103 : Forces 13 101 12 [1,6,10,9,0,11,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step234104 : Forces 13 101 12 [1,6,10,9,0,0,8,11,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step234105 : Forces 13 101 12 [1,6,10,9,0,0,8,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152992 : Forces 13 101 11 [1,6,10,9,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234102⟩, step234103⟩, True.intro⟩, step234104⟩, True.intro⟩, step234105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234106 : Forces 13 101 12 [1,6,0,9,10,0,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step329410 : Forces 13 101 13 [1,6,11,9,10,0,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step329411 : Forces 13 101 13 [1,6,11,9,10,12,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step329412 : Forces 13 101 13 [1,6,11,9,10,0,8,12,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step329413 : Forces 13 101 13 [1,6,11,9,10,0,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234107 : Forces 13 101 12 [1,6,11,9,10,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329411⟩, True.intro⟩, step329412⟩, True.intro⟩, step329413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234108 : Forces 13 101 12 [1,6,0,9,10,11,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step234109 : Forces 13 101 12 [1,6,0,9,10,0,8,11,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step234110 : Forces 13 101 12 [1,6,0,9,10,0,8,0,4,11,3,2] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step152993 : Forces 13 101 11 [1,6,0,9,10,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234107⟩, True.intro⟩, True.intro⟩, step234108⟩, True.intro⟩, step234109⟩, True.intro⟩, step234110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234111 : Forces 13 101 12 [1,6,0,9,0,10,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step234112 : Forces 13 101 12 [1,6,11,9,0,10,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step329414 : Forces 13 101 13 [1,6,0,9,11,10,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329415 : Forces 13 101 13 [1,6,12,9,11,10,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step329416 : Forces 13 101 13 [1,6,0,9,11,10,8,12,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step329417 : Forces 13 101 13 [1,6,0,9,11,10,8,0,4,12,3,2] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step234113 : Forces 13 101 12 [1,6,0,9,11,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329416⟩, True.intro⟩, step329417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329418 : Forces 13 101 13 [1,6,0,9,0,10,8,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329419 : Forces 13 101 13 [1,6,12,9,0,10,8,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step394701 : Forces 13 101 14 [1,6,0,9,12,10,8,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394702 : Forces 13 101 14 [1,6,13,9,12,10,8,11,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step394703 : Forces 13 101 14 [1,6,0,9,12,10,8,11,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step329420 : Forces 13 101 13 [1,6,0,9,12,10,8,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step394701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329421 : Forces 13 101 13 [1,6,0,9,0,10,8,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234114 : Forces 13 101 12 [1,6,0,9,0,10,8,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329419⟩, True.intro⟩, step329420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234115 : Forces 13 101 12 [1,6,0,9,0,10,8,0,4,11,3,2] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step152994 : Forces 13 101 11 [1,6,0,9,0,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234112⟩, True.intro⟩, step234113⟩, True.intro⟩, True.intro⟩, step234114⟩, True.intro⟩, step234115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234116 : Forces 13 101 12 [1,6,0,9,0,0,8,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step234117 : Forces 13 101 12 [1,6,11,9,0,0,8,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step329422 : Forces 13 101 13 [1,6,0,9,11,0,8,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step329423 : Forces 13 101 13 [1,6,12,9,11,0,8,10,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step329424 : Forces 13 101 13 [1,6,0,9,11,12,8,10,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step329425 : Forces 13 101 13 [1,6,0,9,11,0,8,10,4,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step234118 : Forces 13 101 12 [1,6,0,9,11,0,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329423⟩, True.intro⟩, True.intro⟩, step329424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329426 : Forces 13 101 13 [1,6,0,9,0,11,8,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329427 : Forces 13 101 13 [1,6,12,9,0,11,8,10,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step394704 : Forces 13 101 14 [1,6,0,9,12,11,8,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394705 : Forces 13 101 14 [1,6,13,9,12,11,8,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step394706 : Forces 13 101 14 [1,6,0,9,12,11,8,10,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step329428 : Forces 13 101 13 [1,6,0,9,12,11,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329429 : Forces 13 101 13 [1,6,0,9,0,11,8,10,4,12,3,2] [] Required := by
  refine collision 5 7 8 11 19 ?_
  decide +kernel

theorem step234119 : Forces 13 101 12 [1,6,0,9,0,11,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329427⟩, True.intro⟩, step329428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234120 : Forces 13 101 12 [1,6,0,9,0,0,8,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152995 : Forces 13 101 11 [1,6,0,9,0,0,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234117⟩, True.intro⟩, step234118⟩, step234119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152996 : Forces 13 101 11 [1,6,0,9,0,0,8,0,4,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c79a294824318818c2),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step89984 : Forces 13 101 10 [1,6,0,9,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step152991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152992⟩, True.intro⟩, step152993⟩, step152994⟩, True.intro⟩, step152995⟩, True.intro⟩, step152996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152997 : Forces 13 101 11 [1,6,0,0,9,0,8,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step234121 : Forces 13 101 12 [1,6,10,0,9,0,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step329430 : Forces 13 101 13 [1,6,10,11,9,0,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step329431 : Forces 13 101 13 [1,6,10,11,9,12,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step329432 : Forces 13 101 13 [1,6,10,11,9,0,8,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step329433 : Forces 13 101 13 [1,6,10,11,9,0,8,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234122 : Forces 13 101 12 [1,6,10,11,9,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329431⟩, True.intro⟩, step329432⟩, True.intro⟩, step329433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329434 : Forces 13 101 13 [1,6,10,0,9,11,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step329435 : Forces 13 101 13 [1,6,10,12,9,11,8,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step329436 : Forces 13 101 13 [1,6,10,0,9,11,8,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step329437 : Forces 13 101 13 [1,6,10,0,9,11,8,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234123 : Forces 13 101 12 [1,6,10,0,9,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329436⟩, True.intro⟩, step329437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329438 : Forces 13 101 13 [1,6,10,0,9,0,8,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step394707 : Forces 13 101 14 [1,6,10,12,9,0,8,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step394708 : Forces 13 101 14 [1,6,10,12,9,13,8,11,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step394709 : Forces 13 101 14 [1,6,10,12,9,0,8,11,4,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step329439 : Forces 13 101 13 [1,6,10,12,9,0,8,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step394707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394710 : Forces 13 101 14 [1,6,10,0,9,12,8,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step394711 : Forces 13 101 14 [1,6,10,13,9,12,8,11,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step394712 : Forces 13 101 14 [1,6,10,0,9,12,8,11,4,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step329440 : Forces 13 101 13 [1,6,10,0,9,12,8,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step394710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329441 : Forces 13 101 13 [1,6,10,0,9,0,8,11,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step234124 : Forces 13 101 12 [1,6,10,0,9,0,8,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329439⟩, True.intro⟩, step329440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234125 : Forces 13 101 12 [1,6,10,0,9,0,8,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152998 : Forces 13 101 11 [1,6,10,0,9,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234122⟩, True.intro⟩, step234123⟩, True.intro⟩, step234124⟩, True.intro⟩, step234125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234126 : Forces 13 101 12 [1,6,0,10,9,0,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step329442 : Forces 13 101 13 [1,6,11,10,9,0,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step329443 : Forces 13 101 13 [1,6,11,10,9,12,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step394713 : Forces 13 101 14 [1,6,11,10,9,0,8,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step394714 : Forces 13 101 14 [1,6,11,10,9,13,8,12,4,0,3,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step394715 : Forces 13 101 14 [1,6,11,10,9,0,8,12,4,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step329444 : Forces 13 101 13 [1,6,11,10,9,0,8,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329445 : Forces 13 101 13 [1,6,11,10,9,0,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step234127 : Forces 13 101 12 [1,6,11,10,9,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329443⟩, True.intro⟩, step329444⟩, True.intro⟩, step329445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234128 : Forces 13 101 12 [1,6,0,10,9,11,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step234129 : Forces 13 101 12 [1,6,0,10,9,0,8,11,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step234130 : Forces 13 101 12 [1,6,0,10,9,0,8,0,4,11,3,2] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step152999 : Forces 13 101 11 [1,6,0,10,9,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234127⟩, True.intro⟩, True.intro⟩, step234128⟩, True.intro⟩, step234129⟩, True.intro⟩, step234130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234131 : Forces 13 101 12 [1,6,0,0,9,10,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step234132 : Forces 13 101 12 [1,6,11,0,9,10,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step329446 : Forces 13 101 13 [1,6,0,11,9,10,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329447 : Forces 13 101 13 [1,6,12,11,9,10,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step329448 : Forces 13 101 13 [1,6,0,11,9,10,8,12,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step329449 : Forces 13 101 13 [1,6,0,11,9,10,8,0,4,12,3,2] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step234133 : Forces 13 101 12 [1,6,0,11,9,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329448⟩, True.intro⟩, step329449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234134 : Forces 13 101 12 [1,6,0,0,9,10,8,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step234135 : Forces 13 101 12 [1,6,0,0,9,10,8,0,4,11,3,2] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step153000 : Forces 13 101 11 [1,6,0,0,9,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234132⟩, step234133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234134⟩, True.intro⟩, step234135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234136 : Forces 13 101 12 [1,6,0,0,9,0,8,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step234137 : Forces 13 101 12 [1,6,11,0,9,0,8,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step329450 : Forces 13 101 13 [1,6,0,11,9,0,8,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step329451 : Forces 13 101 13 [1,6,12,11,9,0,8,10,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step329452 : Forces 13 101 13 [1,6,0,11,9,12,8,10,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step329453 : Forces 13 101 13 [1,6,0,11,9,0,8,10,4,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step234138 : Forces 13 101 12 [1,6,0,11,9,0,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329451⟩, True.intro⟩, True.intro⟩, step329452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329454 : Forces 13 101 13 [1,6,0,0,9,11,8,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step329455 : Forces 13 101 13 [1,6,12,0,9,11,8,10,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step394716 : Forces 13 101 14 [1,6,0,12,9,11,8,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394717 : Forces 13 101 14 [1,6,13,12,9,11,8,10,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step394718 : Forces 13 101 14 [1,6,0,12,9,11,8,10,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step329456 : Forces 13 101 13 [1,6,0,12,9,11,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329457 : Forces 13 101 13 [1,6,0,0,9,11,8,10,4,12,3,2] [] Required := by
  refine collision 5 7 8 11 19 ?_
  decide +kernel

theorem step234139 : Forces 13 101 12 [1,6,0,0,9,11,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329455⟩, step329456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234140 : Forces 13 101 12 [1,6,0,0,9,0,8,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153001 : Forces 13 101 11 [1,6,0,0,9,0,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234137⟩, step234138⟩, True.intro⟩, step234139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153002 : Forces 13 101 11 [1,6,0,0,9,0,8,0,4,10,3,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step89985 : Forces 13 101 10 [1,6,0,0,9,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step152997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152998⟩, step152999⟩, True.intro⟩, step153000⟩, True.intro⟩, step153001⟩, True.intro⟩, step153002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153003 : Forces 13 101 11 [1,6,0,0,0,9,8,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step153004 : Forces 13 101 11 [1,6,10,0,0,9,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step234141 : Forces 13 101 12 [1,6,0,10,0,9,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step234142 : Forces 13 101 12 [1,6,11,10,0,9,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step329458 : Forces 13 101 13 [1,6,0,10,11,9,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329459 : Forces 13 101 13 [1,6,12,10,11,9,8,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step329460 : Forces 13 101 13 [1,6,0,10,11,9,8,12,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step329461 : Forces 13 101 13 [1,6,0,10,11,9,8,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234143 : Forces 13 101 12 [1,6,0,10,11,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329460⟩, True.intro⟩, step329461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329462 : Forces 13 101 13 [1,6,0,10,0,9,8,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329463 : Forces 13 101 13 [1,6,12,10,0,9,8,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step394719 : Forces 13 101 14 [1,6,0,10,12,9,8,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394720 : Forces 13 101 14 [1,6,13,10,12,9,8,11,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step394721 : Forces 13 101 14 [1,6,0,10,12,9,8,11,4,13,3,2] [] Required := by
  refine collision 3 5 8 12 22 ?_
  decide +kernel

theorem step329464 : Forces 13 101 13 [1,6,0,10,12,9,8,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step394719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329465 : Forces 13 101 13 [1,6,0,10,0,9,8,11,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234144 : Forces 13 101 12 [1,6,0,10,0,9,8,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329463⟩, True.intro⟩, step329464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234145 : Forces 13 101 12 [1,6,0,10,0,9,8,0,4,11,3,2] [] Required := by
  refine priced 3 [(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step153005 : Forces 13 101 11 [1,6,0,10,0,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234142⟩, True.intro⟩, step234143⟩, True.intro⟩, True.intro⟩, step234144⟩, True.intro⟩, step234145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234146 : Forces 13 101 12 [1,6,0,0,10,9,8,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step234147 : Forces 13 101 12 [1,6,11,0,10,9,8,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step329466 : Forces 13 101 13 [1,6,0,11,10,9,8,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329467 : Forces 13 101 13 [1,6,12,11,10,9,8,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step394722 : Forces 13 101 14 [1,6,0,11,10,9,8,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394723 : Forces 13 101 14 [1,6,13,11,10,9,8,12,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step394724 : Forces 13 101 14 [1,6,0,11,10,9,8,12,4,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step329468 : Forces 13 101 13 [1,6,0,11,10,9,8,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329469 : Forces 13 101 13 [1,6,0,11,10,9,8,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234148 : Forces 13 101 12 [1,6,0,11,10,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329468⟩, True.intro⟩, step329469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234149 : Forces 13 101 12 [1,6,0,0,10,9,8,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step234150 : Forces 13 101 12 [1,6,0,0,10,9,8,0,4,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] ?_
  decide +kernel

theorem step153006 : Forces 13 101 11 [1,6,0,0,10,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234147⟩, step234148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234149⟩, True.intro⟩, step234150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234151 : Forces 13 101 12 [1,6,0,0,0,9,8,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step234152 : Forces 13 101 12 [1,6,11,0,0,9,8,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step329470 : Forces 13 101 13 [1,6,0,11,0,9,8,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329471 : Forces 13 101 13 [1,6,12,11,0,9,8,10,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step394725 : Forces 13 101 14 [1,6,0,11,12,9,8,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394726 : Forces 13 101 14 [1,6,13,11,12,9,8,10,4,0,3,2] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step394727 : Forces 13 101 14 [1,6,0,11,12,9,8,10,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step329472 : Forces 13 101 13 [1,6,0,11,12,9,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329473 : Forces 13 101 13 [1,6,0,11,0,9,8,10,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234153 : Forces 13 101 12 [1,6,0,11,0,9,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329471⟩, True.intro⟩, step329472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329474 : Forces 13 101 13 [1,6,0,0,11,9,8,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step329475 : Forces 13 101 13 [1,6,12,0,11,9,8,10,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step394728 : Forces 13 101 14 [1,6,0,12,11,9,8,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394729 : Forces 13 101 14 [1,6,13,12,11,9,8,10,4,0,3,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step394730 : Forces 13 101 14 [1,6,0,12,11,9,8,10,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step329476 : Forces 13 101 13 [1,6,0,12,11,9,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329477 : Forces 13 101 13 [1,6,0,0,11,9,8,10,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step234154 : Forces 13 101 12 [1,6,0,0,11,9,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329475⟩, step329476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234155 : Forces 13 101 12 [1,6,0,0,0,9,8,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step153007 : Forces 13 101 11 [1,6,0,0,0,9,8,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step234151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234152⟩, step234153⟩, step234154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153008 : Forces 13 101 11 [1,6,0,0,0,9,8,0,4,10,3,2] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step89986 : Forces 13 101 10 [1,6,0,0,0,9,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153004⟩, step153005⟩, step153006⟩, True.intro⟩, True.intro⟩, step153007⟩, True.intro⟩, step153008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153009 : Forces 13 101 11 [1,6,0,0,0,0,8,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step153010 : Forces 13 101 11 [1,6,10,0,0,0,8,9,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step234156 : Forces 13 101 12 [1,6,0,10,0,0,8,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step234157 : Forces 13 101 12 [1,6,11,10,0,0,8,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step234158 : Forces 13 101 12 [1,6,0,10,11,0,8,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step329478 : Forces 13 101 13 [1,6,0,10,0,11,8,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329479 : Forces 13 101 13 [1,6,12,10,0,11,8,9,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step428471 : Forces 13 101 15 [1,6,0,10,12,11,8,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428472 : Forces 13 101 15 [1,6,14,10,12,11,8,9,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step428473 : Forces 13 101 15 [1,6,0,10,12,11,8,9,4,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step394731 : Forces 13 101 14 [1,6,0,10,12,11,8,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329480 : Forces 13 101 13 [1,6,0,10,12,11,8,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394731
  decide +kernel

theorem step329481 : Forces 13 101 13 [1,6,0,10,0,11,8,9,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step234159 : Forces 13 101 12 [1,6,0,10,0,11,8,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329479⟩, True.intro⟩, step329480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234160 : Forces 13 101 12 [1,6,0,10,0,0,8,9,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step153011 : Forces 13 101 11 [1,6,0,10,0,0,8,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step234156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234157⟩, True.intro⟩, step234158⟩, step234159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234161 : Forces 13 101 12 [1,6,0,0,10,0,8,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step234162 : Forces 13 101 12 [1,6,11,0,10,0,8,9,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step234163 : Forces 13 101 12 [1,6,0,11,10,0,8,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step234164 : Forces 13 101 12 [1,6,0,0,10,11,8,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step234165 : Forces 13 101 12 [1,6,0,0,10,0,8,9,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step153012 : Forces 13 101 11 [1,6,0,0,10,0,8,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step234161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234162⟩, step234163⟩, True.intro⟩, step234164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234166 : Forces 13 101 12 [1,6,0,0,0,10,8,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step234167 : Forces 13 101 12 [1,6,11,0,0,10,8,9,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step329482 : Forces 13 101 13 [1,6,0,11,0,10,8,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329483 : Forces 13 101 13 [1,6,12,11,0,10,8,9,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step428474 : Forces 13 101 15 [1,6,0,11,12,10,8,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428475 : Forces 13 101 15 [1,6,14,11,12,10,8,9,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step428476 : Forces 13 101 15 [1,6,0,11,12,10,8,9,4,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step394732 : Forces 13 101 14 [1,6,0,11,12,10,8,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329484 : Forces 13 101 13 [1,6,0,11,12,10,8,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394732
  decide +kernel

theorem step329485 : Forces 13 101 13 [1,6,0,11,0,10,8,9,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step234168 : Forces 13 101 12 [1,6,0,11,0,10,8,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329483⟩, True.intro⟩, step329484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234169 : Forces 13 101 12 [1,6,0,0,11,10,8,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step234170 : Forces 13 101 12 [1,6,0,0,0,10,8,9,4,11,3,2] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step153013 : Forces 13 101 11 [1,6,0,0,0,10,8,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step234166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234167⟩, step234168⟩, step234169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153014 : Forces 13 101 11 [1,6,0,0,0,0,8,9,4,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step89987 : Forces 13 101 10 [1,6,0,0,0,0,8,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step153009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153010⟩, step153011⟩, step153012⟩, step153013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89988 : Forces 13 101 10 [1,6,0,0,0,0,8,0,4,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step43301 : Forces 13 101 9 [1,6,0,0,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step89982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89983⟩, step89984⟩, step89985⟩, step89986⟩, True.intro⟩, step89987⟩, True.intro⟩, step89988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89989 : Forces 13 101 10 [1,6,0,0,0,0,0,8,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
