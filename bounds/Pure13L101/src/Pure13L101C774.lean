import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31633 : Forces 13 101 9 [1,0,7,0,0,0,6,0,4,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step122626 : Forces 13 101 11 [1,8,7,0,0,0,6,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step196183 : Forces 13 101 12 [1,8,7,10,0,0,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step285336 : Forces 13 101 13 [1,8,7,10,11,0,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step366566 : Forces 13 101 14 [1,8,7,10,11,12,6,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366567 : Forces 13 101 14 [1,8,7,10,11,12,6,13,4,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step366568 : Forces 13 101 14 [1,8,7,10,11,12,6,0,4,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step285337 : Forces 13 101 13 [1,8,7,10,11,12,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366567⟩, True.intro⟩, step366568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285338 : Forces 13 101 13 [1,8,7,10,11,0,6,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step285339 : Forces 13 101 13 [1,8,7,10,11,0,6,0,4,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step196184 : Forces 13 101 12 [1,8,7,10,11,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285337⟩, True.intro⟩, step285338⟩, True.intro⟩, step285339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196185 : Forces 13 101 12 [1,8,7,10,0,11,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step196186 : Forces 13 101 12 [1,8,7,10,0,0,6,11,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step196187 : Forces 13 101 12 [1,8,7,10,0,0,6,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122627 : Forces 13 101 11 [1,8,7,10,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196184⟩, step196185⟩, True.intro⟩, step196186⟩, True.intro⟩, step196187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196188 : Forces 13 101 12 [1,8,7,0,10,0,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step285340 : Forces 13 101 13 [1,8,7,11,10,0,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step285341 : Forces 13 101 13 [1,8,7,11,10,12,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step285342 : Forces 13 101 13 [1,8,7,11,10,0,6,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step285343 : Forces 13 101 13 [1,8,7,11,10,0,6,0,4,12,2,3] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step196189 : Forces 13 101 12 [1,8,7,11,10,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285341⟩, True.intro⟩, step285342⟩, True.intro⟩, step285343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285344 : Forces 13 101 13 [1,8,7,0,10,11,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step285345 : Forces 13 101 13 [1,8,7,12,10,11,6,0,4,0,2,3] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step285346 : Forces 13 101 13 [1,8,7,0,10,11,6,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step285347 : Forces 13 101 13 [1,8,7,0,10,11,6,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step196190 : Forces 13 101 12 [1,8,7,0,10,11,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285345⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285346⟩, True.intro⟩, step285347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196191 : Forces 13 101 12 [1,8,7,0,10,0,6,11,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step196192 : Forces 13 101 12 [1,8,7,0,10,0,6,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122628 : Forces 13 101 11 [1,8,7,0,10,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196189⟩, True.intro⟩, step196190⟩, True.intro⟩, step196191⟩, True.intro⟩, step196192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122629 : Forces 13 101 11 [1,8,7,0,0,10,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step122630 : Forces 13 101 11 [1,8,7,0,0,0,6,10,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step122631 : Forces 13 101 11 [1,8,7,0,0,0,6,0,4,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step66980 : Forces 13 101 10 [1,8,7,0,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122627⟩, step122628⟩, step122629⟩, True.intro⟩, step122630⟩, True.intro⟩, step122631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31634 : Forces 13 101 9 [1,8,7,0,0,0,6,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66980
  decide +kernel

theorem step66981 : Forces 13 101 10 [1,0,7,8,0,0,6,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step196193 : Forces 13 101 12 [1,9,7,8,0,0,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step285348 : Forces 13 101 13 [1,9,7,8,11,0,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step285349 : Forces 13 101 13 [1,9,7,8,11,12,6,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step285350 : Forces 13 101 13 [1,9,7,8,11,0,6,12,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step285351 : Forces 13 101 13 [1,9,7,8,11,0,6,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step196194 : Forces 13 101 12 [1,9,7,8,11,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285349⟩, True.intro⟩, step285350⟩, True.intro⟩, step285351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196195 : Forces 13 101 12 [1,9,7,8,0,11,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step196196 : Forces 13 101 12 [1,9,7,8,0,0,6,11,4,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step196197 : Forces 13 101 12 [1,9,7,8,0,0,6,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122632 : Forces 13 101 11 [1,9,7,8,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196194⟩, step196195⟩, True.intro⟩, step196196⟩, True.intro⟩, step196197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66982 : Forces 13 101 10 [1,9,7,8,0,0,6,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122632
  decide +kernel

theorem step66983 : Forces 13 101 10 [1,0,7,8,9,0,6,0,4,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step66984 : Forces 13 101 10 [1,0,7,8,0,9,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step66985 : Forces 13 101 10 [1,0,7,8,0,0,6,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step66986 : Forces 13 101 10 [1,0,7,8,0,0,6,0,4,9,2,3] [] Required := by
  refine collision 2 4 8 11 15 ?_
  decide +kernel

theorem step31635 : Forces 13 101 9 [1,0,7,8,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66982⟩, True.intro⟩, True.intro⟩, step66983⟩, step66984⟩, True.intro⟩, step66985⟩, True.intro⟩, step66986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66987 : Forces 13 101 10 [1,0,7,0,8,0,6,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step196198 : Forces 13 101 12 [1,9,7,0,8,0,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step285352 : Forces 13 101 13 [1,9,7,11,8,0,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step285353 : Forces 13 101 13 [1,9,7,11,8,12,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step285354 : Forces 13 101 13 [1,9,7,11,8,0,6,12,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step285355 : Forces 13 101 13 [1,9,7,11,8,0,6,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step196199 : Forces 13 101 12 [1,9,7,11,8,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285353⟩, True.intro⟩, step285354⟩, True.intro⟩, step285355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196200 : Forces 13 101 12 [1,9,7,0,8,11,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step196201 : Forces 13 101 12 [1,9,7,0,8,0,6,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step196202 : Forces 13 101 12 [1,9,7,0,8,0,6,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122633 : Forces 13 101 11 [1,9,7,0,8,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196199⟩, True.intro⟩, step196200⟩, True.intro⟩, step196201⟩, True.intro⟩, step196202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66988 : Forces 13 101 10 [1,9,7,0,8,0,6,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122633
  decide +kernel

theorem step66989 : Forces 13 101 10 [1,0,7,9,8,0,6,0,4,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step122634 : Forces 13 101 11 [1,0,7,0,8,9,6,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step122635 : Forces 13 101 11 [1,10,7,0,8,9,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step122636 : Forces 13 101 11 [1,0,7,10,8,9,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step122637 : Forces 13 101 11 [1,0,7,0,8,9,6,10,4,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step122638 : Forces 13 101 11 [1,0,7,0,8,9,6,0,4,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step66990 : Forces 13 101 10 [1,0,7,0,8,9,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122635⟩, True.intro⟩, step122636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122637⟩, True.intro⟩, step122638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66991 : Forces 13 101 10 [1,0,7,0,8,0,6,9,4,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step66992 : Forces 13 101 10 [1,0,7,0,8,0,6,0,4,9,2,3] [] Required := by
  refine priced 10000 [(357,p 0x64c41c990628f1c83162882),(357,p 0x4c841c78e628d14830e1882),(1429,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step31636 : Forces 13 101 9 [1,0,7,0,8,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66988⟩, True.intro⟩, step66989⟩, True.intro⟩, step66990⟩, True.intro⟩, step66991⟩, True.intro⟩, step66992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66993 : Forces 13 101 10 [1,0,7,0,0,8,6,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step196203 : Forces 13 101 12 [1,9,7,0,0,8,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step196204 : Forces 13 101 12 [1,9,7,11,0,8,6,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step285356 : Forces 13 101 13 [1,9,7,0,11,8,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step285357 : Forces 13 101 13 [1,9,7,12,11,8,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step285358 : Forces 13 101 13 [1,9,7,0,11,8,6,12,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step285359 : Forces 13 101 13 [1,9,7,0,11,8,6,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step196205 : Forces 13 101 12 [1,9,7,0,11,8,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285358⟩, True.intro⟩, step285359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196206 : Forces 13 101 12 [1,9,7,0,0,8,6,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step196207 : Forces 13 101 12 [1,9,7,0,0,8,6,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122639 : Forces 13 101 11 [1,9,7,0,0,8,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196204⟩, step196205⟩, True.intro⟩, True.intro⟩, step196206⟩, True.intro⟩, step196207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66994 : Forces 13 101 10 [1,9,7,0,0,8,6,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122639
  decide +kernel

theorem step66995 : Forces 13 101 10 [1,0,7,9,0,8,6,0,4,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step122640 : Forces 13 101 11 [1,0,7,0,9,8,6,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step122641 : Forces 13 101 11 [1,10,7,0,9,8,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step122642 : Forces 13 101 11 [1,0,7,10,9,8,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step122643 : Forces 13 101 11 [1,0,7,0,9,8,6,10,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step122644 : Forces 13 101 11 [1,0,7,0,9,8,6,0,4,10,2,3] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step66996 : Forces 13 101 10 [1,0,7,0,9,8,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122641⟩, True.intro⟩, step122642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122643⟩, True.intro⟩, step122644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66997 : Forces 13 101 10 [1,0,7,0,0,8,6,9,4,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x64c5245a9044d1483122082),(1,p 0xb10840a1082)] ?_
  decide +kernel

theorem step66998 : Forces 13 101 10 [1,0,7,0,0,8,6,0,4,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step31637 : Forces 13 101 9 [1,0,7,0,0,8,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66994⟩, True.intro⟩, step66995⟩, step66996⟩, True.intro⟩, True.intro⟩, step66997⟩, True.intro⟩, step66998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31638 : Forces 13 101 9 [1,0,7,0,0,0,6,8,4,0,2,3] [] Required := by
  refine priced 10002 [(658,p 0x326292314818a3934cf1883162882),(263,p 0x19314916a4133cb1483122082),(395,p 0xf2c910830e1882),(395,p 0x34b10840e1882)] ?_
  decide +kernel

theorem step31639 : Forces 13 101 9 [1,0,7,0,0,0,6,0,4,8,2,3] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step14293 : Forces 13 101 8 [1,0,7,0,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step31633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31634⟩, True.intro⟩, step31635⟩, step31636⟩, step31637⟩, True.intro⟩, step31638⟩, True.intro⟩, step31639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31640 : Forces 13 101 9 [1,0,0,7,0,0,6,0,4,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step122645 : Forces 13 101 11 [1,8,0,7,0,0,6,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step196208 : Forces 13 101 12 [1,8,10,7,0,0,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step196209 : Forces 13 101 12 [1,8,10,7,11,0,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step196210 : Forces 13 101 12 [1,8,10,7,0,11,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step196211 : Forces 13 101 12 [1,8,10,7,0,0,6,11,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step196212 : Forces 13 101 12 [1,8,10,7,0,0,6,0,4,11,2,3] [] Required := by
  refine collision 2 4 8 11 17 ?_
  decide +kernel

theorem step122646 : Forces 13 101 11 [1,8,10,7,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196209⟩, step196210⟩, True.intro⟩, step196211⟩, True.intro⟩, step196212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196213 : Forces 13 101 12 [1,8,0,7,10,0,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step285360 : Forces 13 101 13 [1,8,11,7,10,0,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step285361 : Forces 13 101 13 [1,8,11,7,10,12,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step285362 : Forces 13 101 13 [1,8,11,7,10,0,6,12,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step285363 : Forces 13 101 13 [1,8,11,7,10,0,6,0,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step196214 : Forces 13 101 12 [1,8,11,7,10,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285361⟩, True.intro⟩, step285362⟩, True.intro⟩, step285363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196215 : Forces 13 101 12 [1,8,0,7,10,11,6,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step196216 : Forces 13 101 12 [1,8,0,7,10,0,6,11,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step196217 : Forces 13 101 12 [1,8,0,7,10,0,6,0,4,11,2,3] [] Required := by
  refine collision 3 5 8 11 17 ?_
  decide +kernel

theorem step122647 : Forces 13 101 11 [1,8,0,7,10,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196214⟩, True.intro⟩, True.intro⟩, step196215⟩, True.intro⟩, step196216⟩, True.intro⟩, step196217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196218 : Forces 13 101 12 [1,8,0,7,0,10,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step285364 : Forces 13 101 13 [1,8,11,7,0,10,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step285365 : Forces 13 101 13 [1,8,11,7,12,10,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step285366 : Forces 13 101 13 [1,8,11,7,0,10,6,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step285367 : Forces 13 101 13 [1,8,11,7,0,10,6,0,4,12,2,3] [] Required := by
  refine collision 2 4 8 11 18 ?_
  decide +kernel

theorem step196219 : Forces 13 101 12 [1,8,11,7,0,10,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285365⟩, True.intro⟩, True.intro⟩, step285366⟩, True.intro⟩, step285367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285368 : Forces 13 101 13 [1,8,0,7,11,10,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285369 : Forces 13 101 13 [1,8,12,7,11,10,6,0,4,0,2,3] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step285370 : Forces 13 101 13 [1,8,0,7,11,10,6,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step285371 : Forces 13 101 13 [1,8,0,7,11,10,6,0,4,12,2,3] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step196220 : Forces 13 101 12 [1,8,0,7,11,10,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285370⟩, True.intro⟩, step285371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285372 : Forces 13 101 13 [1,8,0,7,0,10,6,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285373 : Forces 13 101 13 [1,8,12,7,0,10,6,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step366569 : Forces 13 101 14 [1,8,0,7,12,10,6,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366570 : Forces 13 101 14 [1,8,13,7,12,10,6,11,4,0,2,3] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step366571 : Forces 13 101 14 [1,8,0,7,12,10,6,11,4,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step285374 : Forces 13 101 13 [1,8,0,7,12,10,6,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285375 : Forces 13 101 13 [1,8,0,7,0,10,6,11,4,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step196221 : Forces 13 101 12 [1,8,0,7,0,10,6,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step285372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285373⟩, True.intro⟩, step285374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196222 : Forces 13 101 12 [1,8,0,7,0,10,6,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step122648 : Forces 13 101 11 [1,8,0,7,0,10,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196219⟩, True.intro⟩, step196220⟩, True.intro⟩, True.intro⟩, step196221⟩, True.intro⟩, step196222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196223 : Forces 13 101 12 [1,8,0,7,0,0,6,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step196224 : Forces 13 101 12 [1,8,11,7,0,0,6,10,4,0,2,3] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step285376 : Forces 13 101 13 [1,8,0,7,11,0,6,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step285377 : Forces 13 101 13 [1,8,12,7,11,0,6,10,4,0,2,3] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step285378 : Forces 13 101 13 [1,8,0,7,11,12,6,10,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step285379 : Forces 13 101 13 [1,8,0,7,11,0,6,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step196225 : Forces 13 101 12 [1,8,0,7,11,0,6,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step285376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285377⟩, True.intro⟩, True.intro⟩, step285378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285380 : Forces 13 101 13 [1,8,0,7,0,11,6,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285381 : Forces 13 101 13 [1,8,12,7,0,11,6,10,4,0,2,3] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step285382 : Forces 13 101 13 [1,8,0,7,12,11,6,10,4,0,2,3] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e34518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step285383 : Forces 13 101 13 [1,8,0,7,0,11,6,10,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step196226 : Forces 13 101 12 [1,8,0,7,0,11,6,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step285380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285381⟩, True.intro⟩, step285382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196227 : Forces 13 101 12 [1,8,0,7,0,0,6,10,4,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step122649 : Forces 13 101 11 [1,8,0,7,0,0,6,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step196223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196224⟩, True.intro⟩, step196225⟩, step196226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122650 : Forces 13 101 11 [1,8,0,7,0,0,6,0,4,10,2,3] [] Required := by
  refine priced 8 [(1,p 0x4c941c79e314824318818c2),(1,p 0x4c941c79a294824318818c2)] ?_
  decide +kernel

theorem step66999 : Forces 13 101 10 [1,8,0,7,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122646⟩, True.intro⟩, step122647⟩, step122648⟩, True.intro⟩, step122649⟩, True.intro⟩, step122650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31641 : Forces 13 101 9 [1,8,0,7,0,0,6,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66999
  decide +kernel

theorem step67000 : Forces 13 101 10 [1,0,8,7,0,0,6,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step196228 : Forces 13 101 12 [1,9,8,7,0,0,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step196229 : Forces 13 101 12 [1,9,8,7,11,0,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step196230 : Forces 13 101 12 [1,9,8,7,0,11,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step196231 : Forces 13 101 12 [1,9,8,7,0,0,6,11,4,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step196232 : Forces 13 101 12 [1,9,8,7,0,0,6,0,4,11,2,3] [] Required := by
  refine collision 1 3 8 11 17 ?_
  decide +kernel

theorem step122651 : Forces 13 101 11 [1,9,8,7,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196229⟩, step196230⟩, True.intro⟩, step196231⟩, True.intro⟩, step196232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67001 : Forces 13 101 10 [1,9,8,7,0,0,6,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122651
  decide +kernel

theorem step67002 : Forces 13 101 10 [1,0,8,7,9,0,6,0,4,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step67003 : Forces 13 101 10 [1,0,8,7,0,9,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step67004 : Forces 13 101 10 [1,0,8,7,0,0,6,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step67005 : Forces 13 101 10 [1,0,8,7,0,0,6,0,4,9,2,3] [] Required := by
  refine collision 2 4 8 11 15 ?_
  decide +kernel

theorem step31642 : Forces 13 101 9 [1,0,8,7,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step67000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step67001⟩, True.intro⟩, True.intro⟩, step67002⟩, step67003⟩, True.intro⟩, step67004⟩, True.intro⟩, step67005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67006 : Forces 13 101 10 [1,0,0,7,8,0,6,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step196233 : Forces 13 101 12 [1,9,0,7,8,0,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step285384 : Forces 13 101 13 [1,9,11,7,8,0,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step285385 : Forces 13 101 13 [1,9,11,7,8,12,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step285386 : Forces 13 101 13 [1,9,11,7,8,0,6,12,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step285387 : Forces 13 101 13 [1,9,11,7,8,0,6,0,4,12,2,3] [] Required := by
  refine collision 0 3 8 12 21 ?_
  decide +kernel

theorem step196234 : Forces 13 101 12 [1,9,11,7,8,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285385⟩, True.intro⟩, step285386⟩, True.intro⟩, step285387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285388 : Forces 13 101 13 [1,9,0,7,8,11,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285389 : Forces 13 101 13 [1,9,12,7,8,11,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step285390 : Forces 13 101 13 [1,9,0,7,8,11,6,12,4,0,2,3] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c44618830c2)] ?_
  decide +kernel

theorem step285391 : Forces 13 101 13 [1,9,0,7,8,11,6,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step196235 : Forces 13 101 12 [1,9,0,7,8,11,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285390⟩, True.intro⟩, step285391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196236 : Forces 13 101 12 [1,9,0,7,8,0,6,11,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step196237 : Forces 13 101 12 [1,9,0,7,8,0,6,0,4,11,2,3] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step122652 : Forces 13 101 11 [1,9,0,7,8,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196234⟩, True.intro⟩, True.intro⟩, step196235⟩, True.intro⟩, step196236⟩, True.intro⟩, step196237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67007 : Forces 13 101 10 [1,9,0,7,8,0,6,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122652
  decide +kernel

theorem step67008 : Forces 13 101 10 [1,0,9,7,8,0,6,0,4,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step67009 : Forces 13 101 10 [1,0,0,7,8,9,6,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step67010 : Forces 13 101 10 [1,0,0,7,8,0,6,9,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step67011 : Forces 13 101 10 [1,0,0,7,8,0,6,0,4,9,2,3] [] Required := by
  refine collision 3 5 8 11 15 ?_
  decide +kernel

theorem step31643 : Forces 13 101 9 [1,0,0,7,8,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step67006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step67007⟩, step67008⟩, True.intro⟩, True.intro⟩, step67009⟩, True.intro⟩, step67010⟩, True.intro⟩, step67011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31644 : Forces 13 101 9 [1,0,0,7,0,8,6,0,4,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step31645 : Forces 13 101 9 [1,0,0,7,0,0,6,8,4,0,2,3] [] Required := by
  refine priced 9998 [(278,p 0x326292314818a3934c82907962882),(555,p 0x326292314818a3934472906962882),(834,p 0x631838a1082),(555,p 0x38a1082)] ?_
  decide +kernel

theorem step31646 : Forces 13 101 9 [1,0,0,7,0,0,6,0,4,8,2,3] [] Required := by
  refine priced 9998 [(204,p 0xc9683934472905962882),(204,p 0xc9683934472905922082),(204,p 0xc9683913c72905922082),(408,p 0x990838f34529048e1882),(1837,p 0x10840f2c529048a1082)] ?_
  decide +kernel

theorem step14294 : Forces 13 101 8 [1,0,0,7,0,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step31640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31641⟩, step31642⟩, True.intro⟩, step31643⟩, step31644⟩, True.intro⟩, step31645⟩, True.intro⟩, step31646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31647 : Forces 13 101 9 [1,0,0,0,7,0,6,0,4,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step122653 : Forces 13 101 11 [1,8,0,0,7,0,6,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step196238 : Forces 13 101 12 [1,8,10,0,7,0,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step196239 : Forces 13 101 12 [1,8,10,11,7,0,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step196240 : Forces 13 101 12 [1,8,10,0,7,11,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step285392 : Forces 13 101 13 [1,8,10,0,7,0,6,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step285393 : Forces 13 101 13 [1,8,10,12,7,0,6,11,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step285394 : Forces 13 101 13 [1,8,10,0,7,12,6,11,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step285395 : Forces 13 101 13 [1,8,10,0,7,0,6,11,4,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step196241 : Forces 13 101 12 [1,8,10,0,7,0,6,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step285392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285393⟩, True.intro⟩, step285394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196242 : Forces 13 101 12 [1,8,10,0,7,0,6,0,4,11,2,3] [] Required := by
  refine priced 3 [(1,p 0x990838f18c5162106)] ?_
  decide +kernel

theorem step122654 : Forces 13 101 11 [1,8,10,0,7,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196239⟩, True.intro⟩, step196240⟩, True.intro⟩, step196241⟩, True.intro⟩, step196242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196243 : Forces 13 101 12 [1,8,0,10,7,0,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step285396 : Forces 13 101 13 [1,8,11,10,7,0,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step285397 : Forces 13 101 13 [1,8,11,10,7,12,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step366572 : Forces 13 101 14 [1,8,11,10,7,0,6,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step366573 : Forces 13 101 14 [1,8,11,10,7,13,6,12,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step366574 : Forces 13 101 14 [1,8,11,10,7,0,6,12,4,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step285398 : Forces 13 101 13 [1,8,11,10,7,0,6,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285399 : Forces 13 101 13 [1,8,11,10,7,0,6,0,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step196244 : Forces 13 101 12 [1,8,11,10,7,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285397⟩, True.intro⟩, step285398⟩, True.intro⟩, step285399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196245 : Forces 13 101 12 [1,8,0,10,7,11,6,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step196246 : Forces 13 101 12 [1,8,0,10,7,0,6,11,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step196247 : Forces 13 101 12 [1,8,0,10,7,0,6,0,4,11,2,3] [] Required := by
  refine collision 3 5 8 11 17 ?_
  decide +kernel

theorem step122655 : Forces 13 101 11 [1,8,0,10,7,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196244⟩, True.intro⟩, True.intro⟩, step196245⟩, True.intro⟩, step196246⟩, True.intro⟩, step196247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196248 : Forces 13 101 12 [1,8,0,0,7,10,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step285400 : Forces 13 101 13 [1,8,11,0,7,10,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step285401 : Forces 13 101 13 [1,8,11,12,7,10,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step285402 : Forces 13 101 13 [1,8,11,0,7,10,6,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step285403 : Forces 13 101 13 [1,8,11,0,7,10,6,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step196249 : Forces 13 101 12 [1,8,11,0,7,10,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285402⟩, True.intro⟩, step285403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285404 : Forces 13 101 13 [1,8,0,11,7,10,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285405 : Forces 13 101 13 [1,8,12,11,7,10,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step285406 : Forces 13 101 13 [1,8,0,11,7,10,6,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step285407 : Forces 13 101 13 [1,8,0,11,7,10,6,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step196250 : Forces 13 101 12 [1,8,0,11,7,10,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285406⟩, True.intro⟩, step285407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196251 : Forces 13 101 12 [1,8,0,0,7,10,6,11,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step196252 : Forces 13 101 12 [1,8,0,0,7,10,6,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step122656 : Forces 13 101 11 [1,8,0,0,7,10,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196249⟩, step196250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196251⟩, True.intro⟩, step196252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122657 : Forces 13 101 11 [1,8,0,0,7,0,6,10,4,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262913c518828c2),(416,p 0x19314918a40c51c992628f34518828c2)] ?_
  decide +kernel

theorem step122658 : Forces 13 101 11 [1,8,0,0,7,0,6,0,4,10,2,3] [] Required := by
  refine priced 10002 [(417,p 0x64c41c890628f2c518828c2),(1250,p 0x4c841c78e628b24318818c2),(416,p 0x4c841c78e628b1c318818c2),(1250,p 0x2108)] ?_
  decide +kernel

theorem step67012 : Forces 13 101 10 [1,8,0,0,7,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122654⟩, step122655⟩, True.intro⟩, step122656⟩, True.intro⟩, step122657⟩, True.intro⟩, step122658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31648 : Forces 13 101 9 [1,8,0,0,7,0,6,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step67012
  decide +kernel

theorem step67013 : Forces 13 101 10 [1,0,8,0,7,0,6,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step196253 : Forces 13 101 12 [1,9,8,0,7,0,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step196254 : Forces 13 101 12 [1,9,8,11,7,0,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step196255 : Forces 13 101 12 [1,9,8,0,7,11,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step196256 : Forces 13 101 12 [1,9,8,0,7,0,6,11,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step196257 : Forces 13 101 12 [1,9,8,0,7,0,6,0,4,11,2,3] [] Required := by
  refine collision 1 3 8 11 17 ?_
  decide +kernel

theorem step122659 : Forces 13 101 11 [1,9,8,0,7,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196254⟩, True.intro⟩, step196255⟩, True.intro⟩, step196256⟩, True.intro⟩, step196257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67014 : Forces 13 101 10 [1,9,8,0,7,0,6,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122659
  decide +kernel

theorem step67015 : Forces 13 101 10 [1,0,8,9,7,0,6,0,4,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step122660 : Forces 13 101 11 [1,0,8,0,7,9,6,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step285408 : Forces 13 101 13 [1,10,8,0,7,9,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step285409 : Forces 13 101 13 [1,10,8,12,7,9,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step285410 : Forces 13 101 13 [1,10,8,0,7,9,6,12,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step285411 : Forces 13 101 13 [1,10,8,0,7,9,6,0,4,12,2,3] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step196258 : Forces 13 101 12 [1,10,8,0,7,9,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285410⟩, True.intro⟩, step285411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122661 : Forces 13 101 11 [1,10,8,0,7,9,6,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step196258
  decide +kernel

theorem step122662 : Forces 13 101 11 [1,0,8,10,7,9,6,0,4,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step122663 : Forces 13 101 11 [1,0,8,0,7,9,6,10,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step122664 : Forces 13 101 11 [1,0,8,0,7,9,6,0,4,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step67016 : Forces 13 101 10 [1,0,8,0,7,9,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122661⟩, True.intro⟩, step122662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122663⟩, True.intro⟩, step122664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67017 : Forces 13 101 10 [1,0,8,0,7,0,6,9,4,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step67018 : Forces 13 101 10 [1,0,8,0,7,0,6,0,4,9,2,3] [] Required := by
  refine priced 10000 [(357,p 0x64c41c990628f1c83162882),(357,p 0x4c841c78e628d14830e1882),(1429,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step31649 : Forces 13 101 9 [1,0,8,0,7,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step67013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step67014⟩, True.intro⟩, step67015⟩, True.intro⟩, step67016⟩, True.intro⟩, step67017⟩, True.intro⟩, step67018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67019 : Forces 13 101 10 [1,0,0,8,7,0,6,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step196259 : Forces 13 101 12 [1,9,0,8,7,0,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step285412 : Forces 13 101 13 [1,9,11,8,7,0,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step285413 : Forces 13 101 13 [1,9,11,8,7,12,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step285414 : Forces 13 101 13 [1,9,11,8,7,0,6,12,4,0,2,3] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c99262883103986),(277,p 0x19314918a40c51c99062873103186)] ?_
  decide +kernel

theorem step285415 : Forces 13 101 13 [1,9,11,8,7,0,6,0,4,12,2,3] [] Required := by
  refine collision 0 3 8 12 21 ?_
  decide +kernel

theorem step196260 : Forces 13 101 12 [1,9,11,8,7,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285413⟩, True.intro⟩, step285414⟩, True.intro⟩, step285415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285416 : Forces 13 101 13 [1,9,0,8,7,11,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285417 : Forces 13 101 13 [1,9,12,8,7,11,6,0,4,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step285418 : Forces 13 101 13 [1,9,0,8,7,11,6,12,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step285419 : Forces 13 101 13 [1,9,0,8,7,11,6,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step196261 : Forces 13 101 12 [1,9,0,8,7,11,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285418⟩, True.intro⟩, step285419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196262 : Forces 13 101 12 [1,9,0,8,7,0,6,11,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step196263 : Forces 13 101 12 [1,9,0,8,7,0,6,0,4,11,2,3] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step122665 : Forces 13 101 11 [1,9,0,8,7,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196260⟩, True.intro⟩, True.intro⟩, step196261⟩, True.intro⟩, step196262⟩, True.intro⟩, step196263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67020 : Forces 13 101 10 [1,9,0,8,7,0,6,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122665
  decide +kernel

theorem step67021 : Forces 13 101 10 [1,0,9,8,7,0,6,0,4,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step67022 : Forces 13 101 10 [1,0,0,8,7,9,6,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step67023 : Forces 13 101 10 [1,0,0,8,7,0,6,9,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step67024 : Forces 13 101 10 [1,0,0,8,7,0,6,0,4,9,2,3] [] Required := by
  refine collision 3 5 8 11 15 ?_
  decide +kernel

theorem step31650 : Forces 13 101 9 [1,0,0,8,7,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step67019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step67020⟩, step67021⟩, True.intro⟩, True.intro⟩, step67022⟩, True.intro⟩, step67023⟩, True.intro⟩, step67024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67025 : Forces 13 101 10 [1,0,0,0,7,8,6,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step196264 : Forces 13 101 12 [1,9,0,0,7,8,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step196265 : Forces 13 101 12 [1,9,11,0,7,8,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step285420 : Forces 13 101 13 [1,9,0,11,7,8,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285421 : Forces 13 101 13 [1,9,12,11,7,8,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step285422 : Forces 13 101 13 [1,9,0,11,7,8,6,12,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step285423 : Forces 13 101 13 [1,9,0,11,7,8,6,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step196266 : Forces 13 101 12 [1,9,0,11,7,8,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285422⟩, True.intro⟩, step285423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196267 : Forces 13 101 12 [1,9,0,0,7,8,6,11,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step196268 : Forces 13 101 12 [1,9,0,0,7,8,6,0,4,11,2,3] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step122666 : Forces 13 101 11 [1,9,0,0,7,8,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196265⟩, step196266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196267⟩, True.intro⟩, step196268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67026 : Forces 13 101 10 [1,9,0,0,7,8,6,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122666
  decide +kernel

theorem step122667 : Forces 13 101 11 [1,0,9,0,7,8,6,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step285424 : Forces 13 101 13 [1,10,9,0,7,8,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step285425 : Forces 13 101 13 [1,10,9,12,7,8,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step285426 : Forces 13 101 13 [1,10,9,0,7,8,6,12,4,0,2,3] [] Required := by
  refine priced 34 [(1,p 0x19314918a40c51c78e41852082902),(1,p 0x19314918a40c51c78c41852082902),(1,p 0x19314918a40a51c78c41852082902)] ?_
  decide +kernel

theorem step285427 : Forces 13 101 13 [1,10,9,0,7,8,6,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step196269 : Forces 13 101 12 [1,10,9,0,7,8,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285426⟩, True.intro⟩, step285427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122668 : Forces 13 101 11 [1,10,9,0,7,8,6,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step196269
  decide +kernel

theorem step122669 : Forces 13 101 11 [1,0,9,10,7,8,6,0,4,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step122670 : Forces 13 101 11 [1,0,9,0,7,8,6,10,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step122671 : Forces 13 101 11 [1,0,9,0,7,8,6,0,4,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step67027 : Forces 13 101 10 [1,0,9,0,7,8,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122668⟩, True.intro⟩, step122669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122670⟩, True.intro⟩, step122671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67028 : Forces 13 101 10 [1,0,0,9,7,8,6,0,4,0,2,3] [] Required := by
  refine priced 10002 [(147,p 0x19314932620e2d0612828941079a3082),(735,p 0x64c52499283894185922082),(589,p 0x64c524992838841858e1882)] ?_
  decide +kernel

theorem step67029 : Forces 13 101 10 [1,0,0,0,7,8,6,9,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step67030 : Forces 13 101 10 [1,0,0,0,7,8,6,0,4,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step31651 : Forces 13 101 9 [1,0,0,0,7,8,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step67025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step67026⟩, step67027⟩, step67028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67029⟩, True.intro⟩, step67030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31652 : Forces 13 101 9 [1,0,0,0,7,0,6,8,4,0,2,3] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a39324c51e6962882),(834,p 0x631838a1082),(833,p 0x38a1082)] ?_
  decide +kernel

theorem step31653 : Forces 13 101 9 [1,0,0,0,7,0,6,0,4,8,2,3] [] Required := by
  refine priced 10000 [(357,p 0xc9883911cc51e5962882),(714,p 0x992838f1cc51e58e1882),(1072,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step14295 : Forces 13 101 8 [1,0,0,0,7,0,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step31647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31648⟩, step31649⟩, step31650⟩, True.intro⟩, step31651⟩, True.intro⟩, step31652⟩, True.intro⟩, step31653⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
