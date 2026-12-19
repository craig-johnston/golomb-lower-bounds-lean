import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42023 : Forces 13 101 9 [1,0,4,0,0,0,7,0,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step148467 : Forces 13 101 11 [1,8,4,0,0,0,7,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step148468 : Forces 13 101 11 [1,8,4,10,0,0,7,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c524992838f3452902946),(3333,p 0x21081a294a)] ?_
  decide +kernel

theorem step226186 : Forces 13 101 12 [1,8,4,0,10,0,7,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step226187 : Forces 13 101 12 [1,8,4,11,10,0,7,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x193149264a0e4473143188),(556,p 0xc98a49325071e398a),(1111,p 0x9420318c)] ?_
  decide +kernel

theorem step424702 : Forces 13 101 15 [1,8,4,0,10,11,7,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step424703 : Forces 13 101 15 [1,8,4,14,10,11,7,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step424704 : Forces 13 101 15 [1,8,4,0,10,11,7,14,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step424705 : Forces 13 101 15 [1,8,4,0,10,11,7,0,6,14,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c58a41842082102),(2,p 0x132107122106)] ?_
  decide +kernel

theorem step387813 : Forces 13 101 14 [1,8,4,0,10,11,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step424702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424704⟩, True.intro⟩, step424705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319014 : Forces 13 101 13 [1,8,4,0,10,11,7,0,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387813
  decide +kernel

theorem step226188 : Forces 13 101 12 [1,8,4,0,10,11,7,0,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step319014
  decide +kernel

theorem step424706 : Forces 13 101 15 [1,8,4,0,10,0,7,11,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step424707 : Forces 13 101 15 [1,8,4,14,10,0,7,11,6,0,3,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step424708 : Forces 13 101 15 [1,8,4,0,10,14,7,11,6,0,3,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step424709 : Forces 13 101 15 [1,8,4,0,10,0,7,11,6,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step387814 : Forces 13 101 14 [1,8,4,0,10,0,7,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step424706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424707⟩, True.intro⟩, step424708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319015 : Forces 13 101 13 [1,8,4,0,10,0,7,11,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387814
  decide +kernel

theorem step226189 : Forces 13 101 12 [1,8,4,0,10,0,7,11,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step319015
  decide +kernel

theorem step226190 : Forces 13 101 12 [1,8,4,0,10,0,7,0,6,11,3,2] [] Required := by
  refine priced 5 [(1,p 0x990838f1cc5162906),(1,p 0x1084063182108),(1,p 0x4210)] ?_
  decide +kernel

theorem step148469 : Forces 13 101 11 [1,8,4,0,10,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step226186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step226187⟩, True.intro⟩, step226188⟩, True.intro⟩, step226189⟩, True.intro⟩, step226190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226191 : Forces 13 101 12 [1,8,4,0,0,10,7,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step226192 : Forces 13 101 12 [1,8,4,11,0,10,7,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e3452902946),(3333,p 0x8420294a)] ?_
  decide +kernel

theorem step424710 : Forces 13 101 15 [1,8,4,0,11,10,7,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step441611 : Forces 13 101 16 [1,8,4,14,11,10,7,0,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step441612 : Forces 13 101 16 [1,8,4,14,11,10,7,15,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step441613 : Forces 13 101 16 [1,8,4,14,11,10,7,0,6,15,3,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step424711 : Forces 13 101 15 [1,8,4,14,11,10,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step441611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441612⟩, True.intro⟩, step441613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424712 : Forces 13 101 15 [1,8,4,0,11,10,7,14,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step424713 : Forces 13 101 15 [1,8,4,0,11,10,7,0,6,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step387815 : Forces 13 101 14 [1,8,4,0,11,10,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step424710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424712⟩, True.intro⟩, step424713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319016 : Forces 13 101 13 [1,8,4,0,11,10,7,0,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387815
  decide +kernel

theorem step226193 : Forces 13 101 12 [1,8,4,0,11,10,7,0,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step319016
  decide +kernel

theorem step226194 : Forces 13 101 12 [1,8,4,0,0,10,7,11,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step226195 : Forces 13 101 12 [1,8,4,0,0,10,7,0,6,11,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step148470 : Forces 13 101 11 [1,8,4,0,0,10,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step226191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step226192⟩, step226193⟩, True.intro⟩, True.intro⟩, step226194⟩, True.intro⟩, step226195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226196 : Forces 13 101 12 [1,8,4,0,0,0,7,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step226197 : Forces 13 101 12 [1,8,4,11,0,0,7,10,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step424714 : Forces 13 101 15 [1,8,4,0,11,0,7,10,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step441614 : Forces 13 101 16 [1,8,4,14,11,0,7,10,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step441615 : Forces 13 101 16 [1,8,4,14,11,15,7,10,6,0,3,2] [] Required := by
  refine collision 0 5 5 9 38 ?_
  decide +kernel

theorem step441616 : Forces 13 101 16 [1,8,4,14,11,0,7,10,6,15,3,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step424715 : Forces 13 101 15 [1,8,4,14,11,0,7,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step441614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441617 : Forces 13 101 16 [1,8,4,0,11,14,7,10,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450822 : Forces 13 101 19 [1,8,4,15,11,14,7,10,6,0,3,2] [18] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450823 : Forces 13 101 19 [1,8,4,15,11,14,7,10,6,18,3,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step450323 : Forces 13 101 18 [1,8,4,15,11,14,7,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step450822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448416 : Forces 13 101 17 [1,8,4,15,11,14,7,10,6,0,3,2] [] Required := by
  refine advance 6 8 ?_ step450323
  decide +kernel

theorem step441618 : Forces 13 101 16 [1,8,4,15,11,14,7,10,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step448416
  decide +kernel

theorem step441619 : Forces 13 101 16 [1,8,4,0,11,14,7,10,6,15,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step424716 : Forces 13 101 15 [1,8,4,0,11,14,7,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step441617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424717 : Forces 13 101 15 [1,8,4,0,11,0,7,10,6,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step387816 : Forces 13 101 14 [1,8,4,0,11,0,7,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step424714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424715⟩, True.intro⟩, step424716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319017 : Forces 13 101 13 [1,8,4,0,11,0,7,10,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387816
  decide +kernel

theorem step226198 : Forces 13 101 12 [1,8,4,0,11,0,7,10,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step319017
  decide +kernel

theorem step424718 : Forces 13 101 15 [1,8,4,0,0,11,7,10,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step424719 : Forces 13 101 15 [1,8,4,14,0,11,7,10,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step441620 : Forces 13 101 16 [1,8,4,0,14,11,7,10,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441621 : Forces 13 101 16 [1,8,4,15,14,11,7,10,6,0,3,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step441622 : Forces 13 101 16 [1,8,4,0,14,11,7,10,6,15,3,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step424720 : Forces 13 101 15 [1,8,4,0,14,11,7,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step441620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424721 : Forces 13 101 15 [1,8,4,0,0,11,7,10,6,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step387817 : Forces 13 101 14 [1,8,4,0,0,11,7,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step424718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424719⟩, step424720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319018 : Forces 13 101 13 [1,8,4,0,0,11,7,10,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387817
  decide +kernel

theorem step226199 : Forces 13 101 12 [1,8,4,0,0,11,7,10,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step319018
  decide +kernel

theorem step226200 : Forces 13 101 12 [1,8,4,0,0,0,7,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step148471 : Forces 13 101 11 [1,8,4,0,0,0,7,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step226196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step226197⟩, step226198⟩, step226199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148472 : Forces 13 101 11 [1,8,4,0,0,0,7,0,6,10,3,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step86904 : Forces 13 101 10 [1,8,4,0,0,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step148467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148468⟩, step148469⟩, step148470⟩, True.intro⟩, step148471⟩, True.intro⟩, step148472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42024 : Forces 13 101 9 [1,8,4,0,0,0,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step86904
  decide +kernel

theorem step86905 : Forces 13 101 10 [1,0,4,8,0,0,7,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step86906 : Forces 13 101 10 [1,9,4,8,0,0,7,0,6,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1931492a4a0e4cf18a40a51852882942),(769,p 0x64c524992838f3462902946),(1539,p 0x8420318c)] ?_
  decide +kernel

theorem step86907 : Forces 13 101 10 [1,0,4,8,9,0,7,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step86908 : Forces 13 101 10 [1,0,4,8,0,9,7,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step148473 : Forces 13 101 11 [1,0,4,8,0,0,7,9,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step148474 : Forces 13 101 11 [1,10,4,8,0,0,7,9,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step148475 : Forces 13 101 11 [1,0,4,8,10,0,7,9,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step148476 : Forces 13 101 11 [1,0,4,8,0,10,7,9,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step148477 : Forces 13 101 11 [1,0,4,8,0,0,7,9,6,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step86909 : Forces 13 101 10 [1,0,4,8,0,0,7,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step148473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148474⟩, True.intro⟩, True.intro⟩, step148475⟩, step148476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86910 : Forces 13 101 10 [1,0,4,8,0,0,7,0,6,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step42025 : Forces 13 101 9 [1,0,4,8,0,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step86905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86906⟩, True.intro⟩, True.intro⟩, step86907⟩, step86908⟩, True.intro⟩, step86909⟩, True.intro⟩, step86910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86911 : Forces 13 101 10 [1,0,4,0,8,0,7,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step226201 : Forces 13 101 12 [1,9,4,0,8,0,7,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step226202 : Forces 13 101 12 [1,9,4,11,8,0,7,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x193149264a0e4473143188),(556,p 0xc98a49325071e398a),(1111,p 0x9420318c)] ?_
  decide +kernel

theorem step319019 : Forces 13 101 13 [1,9,4,0,8,11,7,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step319020 : Forces 13 101 13 [1,9,4,12,8,11,7,0,6,0,3,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step319021 : Forces 13 101 13 [1,9,4,0,8,11,7,12,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step319022 : Forces 13 101 13 [1,9,4,0,8,11,7,0,6,12,3,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step226203 : Forces 13 101 12 [1,9,4,0,8,11,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step319019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step319020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319021⟩, True.intro⟩, step319022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319023 : Forces 13 101 13 [1,9,4,0,8,0,7,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step319024 : Forces 13 101 13 [1,9,4,12,8,0,7,11,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step441623 : Forces 13 101 16 [1,9,4,0,8,12,7,11,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441624 : Forces 13 101 16 [1,9,4,15,8,12,7,11,6,0,3,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step441625 : Forces 13 101 16 [1,9,4,0,8,12,7,11,6,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step424722 : Forces 13 101 15 [1,9,4,0,8,12,7,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step441623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387818 : Forces 13 101 14 [1,9,4,0,8,12,7,11,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step424722
  decide +kernel

theorem step319025 : Forces 13 101 13 [1,9,4,0,8,12,7,11,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step387818
  decide +kernel

theorem step319026 : Forces 13 101 13 [1,9,4,0,8,0,7,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226204 : Forces 13 101 12 [1,9,4,0,8,0,7,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step319023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step319024⟩, True.intro⟩, step319025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226205 : Forces 13 101 12 [1,9,4,0,8,0,7,0,6,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step148478 : Forces 13 101 11 [1,9,4,0,8,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step226201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step226202⟩, True.intro⟩, step226203⟩, True.intro⟩, step226204⟩, True.intro⟩, step226205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86912 : Forces 13 101 10 [1,9,4,0,8,0,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148478
  decide +kernel

theorem step86913 : Forces 13 101 10 [1,0,4,9,8,0,7,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step148479 : Forces 13 101 11 [1,0,4,0,8,9,7,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step319027 : Forces 13 101 13 [1,10,4,0,8,9,7,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step319028 : Forces 13 101 13 [1,10,4,12,8,9,7,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step387819 : Forces 13 101 14 [1,10,4,0,8,9,7,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step387820 : Forces 13 101 14 [1,10,4,13,8,9,7,12,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step387821 : Forces 13 101 14 [1,10,4,0,8,9,7,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step319029 : Forces 13 101 13 [1,10,4,0,8,9,7,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step387819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319030 : Forces 13 101 13 [1,10,4,0,8,9,7,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step226206 : Forces 13 101 12 [1,10,4,0,8,9,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step319027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step319028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319029⟩, True.intro⟩, step319030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148480 : Forces 13 101 11 [1,10,4,0,8,9,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step226206
  decide +kernel

theorem step148481 : Forces 13 101 11 [1,0,4,10,8,9,7,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step148482 : Forces 13 101 11 [1,0,4,0,8,9,7,10,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step148483 : Forces 13 101 11 [1,0,4,0,8,9,7,0,6,10,3,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step86914 : Forces 13 101 10 [1,0,4,0,8,9,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step148479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148480⟩, True.intro⟩, step148481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148482⟩, True.intro⟩, step148483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148484 : Forces 13 101 11 [1,0,4,0,8,0,7,9,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step148485 : Forces 13 101 11 [1,10,4,0,8,0,7,9,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step148486 : Forces 13 101 11 [1,0,4,10,8,0,7,9,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step226207 : Forces 13 101 12 [1,0,4,0,8,10,7,9,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step226208 : Forces 13 101 12 [1,11,4,0,8,10,7,9,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step226209 : Forces 13 101 12 [1,0,4,11,8,10,7,9,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step226210 : Forces 13 101 12 [1,0,4,0,8,10,7,9,6,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148487 : Forces 13 101 11 [1,0,4,0,8,10,7,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step226207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226208⟩, True.intro⟩, step226209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148488 : Forces 13 101 11 [1,0,4,0,8,0,7,9,6,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step86915 : Forces 13 101 10 [1,0,4,0,8,0,7,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step148484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148485⟩, True.intro⟩, step148486⟩, True.intro⟩, step148487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86916 : Forces 13 101 10 [1,0,4,0,8,0,7,0,6,9,3,2] [] Required := by
  refine priced 10002 [(417,p 0x64c41c990628f1883162882),(416,p 0x4c841c88e628b14830e1882),(1250,p 0x44841c78c628b10830e1882),(417,p 0x4210)] ?_
  decide +kernel

theorem step42026 : Forces 13 101 9 [1,0,4,0,8,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step86911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86912⟩, True.intro⟩, step86913⟩, True.intro⟩, step86914⟩, True.intro⟩, step86915⟩, True.intro⟩, step86916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86917 : Forces 13 101 10 [1,0,4,0,0,8,7,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step226211 : Forces 13 101 12 [1,9,4,0,0,8,7,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step226212 : Forces 13 101 12 [1,9,4,11,0,8,7,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step319031 : Forces 13 101 13 [1,9,4,0,11,8,7,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step319032 : Forces 13 101 13 [1,9,4,12,11,8,7,0,6,0,3,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step319033 : Forces 13 101 13 [1,9,4,0,11,8,7,12,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step319034 : Forces 13 101 13 [1,9,4,0,11,8,7,0,6,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step226213 : Forces 13 101 12 [1,9,4,0,11,8,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step319031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step319032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319033⟩, True.intro⟩, step319034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319035 : Forces 13 101 13 [1,9,4,0,0,8,7,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step319036 : Forces 13 101 13 [1,9,4,12,0,8,7,11,6,0,3,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step448417 : Forces 13 101 17 [1,9,4,0,12,8,7,11,6,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448418 : Forces 13 101 17 [1,9,4,16,12,8,7,11,6,0,3,2] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step448419 : Forces 13 101 17 [1,9,4,0,12,8,7,11,6,16,3,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step441626 : Forces 13 101 16 [1,9,4,0,12,8,7,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step448417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424723 : Forces 13 101 15 [1,9,4,0,12,8,7,11,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step441626
  decide +kernel

theorem step387822 : Forces 13 101 14 [1,9,4,0,12,8,7,11,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step424723
  decide +kernel

theorem step319037 : Forces 13 101 13 [1,9,4,0,12,8,7,11,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step387822
  decide +kernel

theorem step319038 : Forces 13 101 13 [1,9,4,0,0,8,7,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226214 : Forces 13 101 12 [1,9,4,0,0,8,7,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step319035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step319036⟩, step319037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226215 : Forces 13 101 12 [1,9,4,0,0,8,7,0,6,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step148489 : Forces 13 101 11 [1,9,4,0,0,8,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step226211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step226212⟩, step226213⟩, True.intro⟩, True.intro⟩, step226214⟩, True.intro⟩, step226215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86918 : Forces 13 101 10 [1,9,4,0,0,8,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148489
  decide +kernel

theorem step86919 : Forces 13 101 10 [1,0,4,9,0,8,7,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step148490 : Forces 13 101 11 [1,0,4,0,9,8,7,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step148491 : Forces 13 101 11 [1,10,4,0,9,8,7,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step148492 : Forces 13 101 11 [1,0,4,10,9,8,7,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step148493 : Forces 13 101 11 [1,0,4,0,9,8,7,10,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step148494 : Forces 13 101 11 [1,0,4,0,9,8,7,0,6,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86920 : Forces 13 101 10 [1,0,4,0,9,8,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step148490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148491⟩, True.intro⟩, step148492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148493⟩, True.intro⟩, step148494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86921 : Forces 13 101 10 [1,0,4,0,0,8,7,9,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step86922 : Forces 13 101 10 [1,0,4,0,0,8,7,0,6,9,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step42027 : Forces 13 101 9 [1,0,4,0,0,8,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step86917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86918⟩, True.intro⟩, step86919⟩, step86920⟩, True.intro⟩, True.intro⟩, step86921⟩, True.intro⟩, step86922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86923 : Forces 13 101 10 [1,0,4,0,0,0,7,8,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step86924 : Forces 13 101 10 [1,9,4,0,0,0,7,8,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step148495 : Forces 13 101 11 [1,0,4,9,0,0,7,8,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step148496 : Forces 13 101 11 [1,10,4,9,0,0,7,8,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step148497 : Forces 13 101 11 [1,0,4,9,10,0,7,8,6,0,3,2] [] Required := by
  refine priced 10000 [(882,p 0xc98a48c520528e4c8314398818c3162882),(294,p 0xc94a48f18c5122082),(295,p 0x18c60e1882)] ?_
  decide +kernel

theorem step226216 : Forces 13 101 12 [1,0,4,9,0,10,7,8,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step226217 : Forces 13 101 12 [1,11,4,9,0,10,7,8,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step226218 : Forces 13 101 12 [1,0,4,9,11,10,7,8,6,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step226219 : Forces 13 101 12 [1,0,4,9,0,10,7,8,6,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step148498 : Forces 13 101 11 [1,0,4,9,0,10,7,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step226216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226217⟩, True.intro⟩, True.intro⟩, step226218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148499 : Forces 13 101 11 [1,0,4,9,0,0,7,8,6,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86925 : Forces 13 101 10 [1,0,4,9,0,0,7,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step148495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148496⟩, True.intro⟩, True.intro⟩, step148497⟩, step148498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148500 : Forces 13 101 11 [1,0,4,0,9,0,7,8,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step148501 : Forces 13 101 11 [1,10,4,0,9,0,7,8,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step148502 : Forces 13 101 11 [1,0,4,10,9,0,7,8,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step226220 : Forces 13 101 12 [1,0,4,0,9,10,7,8,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step226221 : Forces 13 101 12 [1,11,4,0,9,10,7,8,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step226222 : Forces 13 101 12 [1,0,4,11,9,10,7,8,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step226223 : Forces 13 101 12 [1,0,4,0,9,10,7,8,6,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step148503 : Forces 13 101 11 [1,0,4,0,9,10,7,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step226220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226221⟩, True.intro⟩, step226222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148504 : Forces 13 101 11 [1,0,4,0,9,0,7,8,6,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86926 : Forces 13 101 10 [1,0,4,0,9,0,7,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step148500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148501⟩, True.intro⟩, step148502⟩, True.intro⟩, step148503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148505 : Forces 13 101 11 [1,0,4,0,0,9,7,8,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step148506 : Forces 13 101 11 [1,10,4,0,0,9,7,8,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step148507 : Forces 13 101 11 [1,0,4,10,0,9,7,8,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step226224 : Forces 13 101 12 [1,0,4,0,10,9,7,8,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step226225 : Forces 13 101 12 [1,11,4,0,10,9,7,8,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step226226 : Forces 13 101 12 [1,0,4,11,10,9,7,8,6,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step226227 : Forces 13 101 12 [1,0,4,0,10,9,7,8,6,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step148508 : Forces 13 101 11 [1,0,4,0,10,9,7,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step226224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226225⟩, True.intro⟩, step226226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148509 : Forces 13 101 11 [1,0,4,0,0,9,7,8,6,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86927 : Forces 13 101 10 [1,0,4,0,0,9,7,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step148505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148506⟩, True.intro⟩, step148507⟩, step148508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86928 : Forces 13 101 10 [1,0,4,0,0,0,7,8,6,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step42028 : Forces 13 101 9 [1,0,4,0,0,0,7,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step86923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86924⟩, True.intro⟩, step86925⟩, step86926⟩, step86927⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42029 : Forces 13 101 9 [1,0,4,0,0,0,7,0,6,8,3,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step19062 : Forces 13 101 8 [1,0,4,0,0,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step42023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42024⟩, True.intro⟩, step42025⟩, step42026⟩, step42027⟩, True.intro⟩, step42028⟩, True.intro⟩, step42029⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
