import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step144445 : Forces 13 101 11 [1,4,9,0,0,7,0,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step222734 : Forces 13 101 12 [1,4,9,10,0,7,0,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step222735 : Forces 13 101 12 [1,4,9,10,11,7,0,0,3,0,6,2] [] Required := by
  refine priced 7 [(1,p 0xc98a4954c939839ca)] ?_
  decide +kernel

theorem step316174 : Forces 13 101 13 [1,4,9,10,0,7,11,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step316175 : Forces 13 101 13 [1,4,9,10,12,7,11,0,3,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step316176 : Forces 13 101 13 [1,4,9,10,0,7,11,12,3,0,6,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step316177 : Forces 13 101 13 [1,4,9,10,0,7,11,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step222736 : Forces 13 101 12 [1,4,9,10,0,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316175⟩, True.intro⟩, True.intro⟩, step316176⟩, True.intro⟩, step316177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222737 : Forces 13 101 12 [1,4,9,10,0,7,0,11,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step222738 : Forces 13 101 12 [1,4,9,10,0,7,0,0,3,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step144446 : Forces 13 101 11 [1,4,9,10,0,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222735⟩, True.intro⟩, step222736⟩, step222737⟩, True.intro⟩, step222738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222739 : Forces 13 101 12 [1,4,9,0,10,7,0,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step316178 : Forces 13 101 13 [1,4,9,11,10,7,0,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step440617 : Forces 13 101 16 [1,4,9,11,10,7,12,0,3,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440618 : Forces 13 101 16 [1,4,9,11,10,7,12,15,3,0,6,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step440619 : Forces 13 101 16 [1,4,9,11,10,7,12,0,3,15,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step423152 : Forces 13 101 15 [1,4,9,11,10,7,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step440617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440618⟩, True.intro⟩, step440619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385880 : Forces 13 101 14 [1,4,9,11,10,7,12,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step423152
  decide +kernel

theorem step316179 : Forces 13 101 13 [1,4,9,11,10,7,12,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step385880
  decide +kernel

theorem step316180 : Forces 13 101 13 [1,4,9,11,10,7,0,12,3,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step316181 : Forces 13 101 13 [1,4,9,11,10,7,0,0,3,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step222740 : Forces 13 101 12 [1,4,9,11,10,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316179⟩, step316180⟩, True.intro⟩, step316181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316182 : Forces 13 101 13 [1,4,9,0,10,7,11,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440620 : Forces 13 101 16 [1,4,9,12,10,7,11,0,3,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440621 : Forces 13 101 16 [1,4,9,12,10,7,11,15,3,0,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step440622 : Forces 13 101 16 [1,4,9,12,10,7,11,0,3,15,6,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step423153 : Forces 13 101 15 [1,4,9,12,10,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step440620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440621⟩, True.intro⟩, step440622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385881 : Forces 13 101 14 [1,4,9,12,10,7,11,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step423153
  decide +kernel

theorem step316183 : Forces 13 101 13 [1,4,9,12,10,7,11,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step385881
  decide +kernel

theorem step447918 : Forces 13 101 17 [1,4,9,0,10,7,11,12,3,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447919 : Forces 13 101 17 [1,4,9,16,10,7,11,12,3,0,6,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step447920 : Forces 13 101 17 [1,4,9,0,10,7,11,12,3,16,6,2] [] Required := by
  refine priced 1 [(1,p 0x2108)] ?_
  decide +kernel

theorem step440623 : Forces 13 101 16 [1,4,9,0,10,7,11,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step447918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423154 : Forces 13 101 15 [1,4,9,0,10,7,11,12,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step440623
  decide +kernel

theorem step385882 : Forces 13 101 14 [1,4,9,0,10,7,11,12,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step423154
  decide +kernel

theorem step316184 : Forces 13 101 13 [1,4,9,0,10,7,11,12,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step385882
  decide +kernel

theorem step316185 : Forces 13 101 13 [1,4,9,0,10,7,11,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step222741 : Forces 13 101 12 [1,4,9,0,10,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316184⟩, True.intro⟩, step316185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222742 : Forces 13 101 12 [1,4,9,0,10,7,0,11,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step222743 : Forces 13 101 12 [1,4,9,0,10,7,0,0,3,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step144447 : Forces 13 101 11 [1,4,9,0,10,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222740⟩, True.intro⟩, True.intro⟩, step222741⟩, step222742⟩, True.intro⟩, step222743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222744 : Forces 13 101 12 [1,4,9,0,0,7,10,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step316186 : Forces 13 101 13 [1,4,9,11,0,7,10,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step440624 : Forces 13 101 16 [1,4,9,11,12,7,10,0,3,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440625 : Forces 13 101 16 [1,4,9,11,12,7,10,15,3,0,6,2] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step440626 : Forces 13 101 16 [1,4,9,11,12,7,10,0,3,15,6,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step423155 : Forces 13 101 15 [1,4,9,11,12,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step440624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440625⟩, True.intro⟩, step440626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385883 : Forces 13 101 14 [1,4,9,11,12,7,10,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step423155
  decide +kernel

theorem step316187 : Forces 13 101 13 [1,4,9,11,12,7,10,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step385883
  decide +kernel

theorem step316188 : Forces 13 101 13 [1,4,9,11,0,7,10,12,3,0,6,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step316189 : Forces 13 101 13 [1,4,9,11,0,7,10,0,3,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step222745 : Forces 13 101 12 [1,4,9,11,0,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316187⟩, True.intro⟩, True.intro⟩, step316188⟩, True.intro⟩, step316189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316190 : Forces 13 101 13 [1,4,9,0,11,7,10,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440627 : Forces 13 101 16 [1,4,9,12,11,7,10,0,3,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440628 : Forces 13 101 16 [1,4,9,12,11,7,10,15,3,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step440629 : Forces 13 101 16 [1,4,9,12,11,7,10,0,3,15,6,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step423156 : Forces 13 101 15 [1,4,9,12,11,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step440627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440628⟩, True.intro⟩, step440629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385884 : Forces 13 101 14 [1,4,9,12,11,7,10,0,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step423156
  decide +kernel

theorem step316191 : Forces 13 101 13 [1,4,9,12,11,7,10,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step385884
  decide +kernel

theorem step447921 : Forces 13 101 17 [1,4,9,0,11,7,10,12,3,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447922 : Forces 13 101 17 [1,4,9,16,11,7,10,12,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step447923 : Forces 13 101 17 [1,4,9,0,11,7,10,12,3,16,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step440630 : Forces 13 101 16 [1,4,9,0,11,7,10,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step447921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423157 : Forces 13 101 15 [1,4,9,0,11,7,10,12,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step440630
  decide +kernel

theorem step385885 : Forces 13 101 14 [1,4,9,0,11,7,10,12,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step423157
  decide +kernel

theorem step316192 : Forces 13 101 13 [1,4,9,0,11,7,10,12,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step385885
  decide +kernel

theorem step316193 : Forces 13 101 13 [1,4,9,0,11,7,10,0,3,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step222746 : Forces 13 101 12 [1,4,9,0,11,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316192⟩, True.intro⟩, step316193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222747 : Forces 13 101 12 [1,4,9,0,0,7,10,11,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step222748 : Forces 13 101 12 [1,4,9,0,0,7,10,0,3,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step144448 : Forces 13 101 11 [1,4,9,0,0,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222745⟩, step222746⟩, True.intro⟩, True.intro⟩, step222747⟩, True.intro⟩, step222748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144449 : Forces 13 101 11 [1,4,9,0,0,7,0,10,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step144450 : Forces 13 101 11 [1,4,9,0,0,7,0,0,3,10,6,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step83497 : Forces 13 101 10 [1,4,9,0,0,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144446⟩, step144447⟩, True.intro⟩, step144448⟩, step144449⟩, True.intro⟩, step144450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144451 : Forces 13 101 11 [1,4,0,9,0,7,0,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step222749 : Forces 13 101 12 [1,4,10,9,0,7,0,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step222750 : Forces 13 101 12 [1,4,10,9,11,7,0,0,3,0,6,2] [] Required := by
  refine priced 7 [(1,p 0xc98a4954c939839ca)] ?_
  decide +kernel

theorem step316194 : Forces 13 101 13 [1,4,10,9,0,7,11,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step316195 : Forces 13 101 13 [1,4,10,9,12,7,11,0,3,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step316196 : Forces 13 101 13 [1,4,10,9,0,7,11,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316197 : Forces 13 101 13 [1,4,10,9,0,7,11,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step222751 : Forces 13 101 12 [1,4,10,9,0,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316195⟩, True.intro⟩, True.intro⟩, step316196⟩, True.intro⟩, step316197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222752 : Forces 13 101 12 [1,4,10,9,0,7,0,11,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step222753 : Forces 13 101 12 [1,4,10,9,0,7,0,0,3,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step144452 : Forces 13 101 11 [1,4,10,9,0,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222750⟩, True.intro⟩, step222751⟩, step222752⟩, True.intro⟩, step222753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222754 : Forces 13 101 12 [1,4,0,9,10,7,0,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step222755 : Forces 13 101 12 [1,4,11,9,10,7,0,0,3,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x19314932992730739439c8),(1,p 0x1931492a992730739439c8)] ?_
  decide +kernel

theorem step316198 : Forces 13 101 13 [1,4,0,9,10,7,11,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316199 : Forces 13 101 13 [1,4,12,9,10,7,11,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step316200 : Forces 13 101 13 [1,4,0,9,10,7,11,12,3,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step316201 : Forces 13 101 13 [1,4,0,9,10,7,11,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step222756 : Forces 13 101 12 [1,4,0,9,10,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316200⟩, True.intro⟩, step316201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316202 : Forces 13 101 13 [1,4,0,9,10,7,0,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step316203 : Forces 13 101 13 [1,4,12,9,10,7,0,11,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step316204 : Forces 13 101 13 [1,4,0,9,10,7,12,11,3,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step316205 : Forces 13 101 13 [1,4,0,9,10,7,0,11,3,12,6,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step222757 : Forces 13 101 12 [1,4,0,9,10,7,0,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316204⟩, True.intro⟩, True.intro⟩, step316205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222758 : Forces 13 101 12 [1,4,0,9,10,7,0,0,3,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step144453 : Forces 13 101 11 [1,4,0,9,10,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222756⟩, step222757⟩, True.intro⟩, step222758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222759 : Forces 13 101 12 [1,4,0,9,0,7,10,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step316206 : Forces 13 101 13 [1,4,11,9,0,7,10,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step385886 : Forces 13 101 14 [1,4,11,9,12,7,10,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step385887 : Forces 13 101 14 [1,4,11,9,12,7,10,13,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step385888 : Forces 13 101 14 [1,4,11,9,12,7,10,0,3,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step316207 : Forces 13 101 13 [1,4,11,9,12,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step385886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385887⟩, True.intro⟩, step385888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316208 : Forces 13 101 13 [1,4,11,9,0,7,10,12,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step316209 : Forces 13 101 13 [1,4,11,9,0,7,10,0,3,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step222760 : Forces 13 101 12 [1,4,11,9,0,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316207⟩, True.intro⟩, True.intro⟩, step316208⟩, True.intro⟩, step316209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316210 : Forces 13 101 13 [1,4,0,9,11,7,10,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316211 : Forces 13 101 13 [1,4,12,9,11,7,10,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step385889 : Forces 13 101 14 [1,4,0,9,11,7,10,12,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385890 : Forces 13 101 14 [1,4,13,9,11,7,10,12,3,0,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step385891 : Forces 13 101 14 [1,4,0,9,11,7,10,12,3,13,6,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step316212 : Forces 13 101 13 [1,4,0,9,11,7,10,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step385889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316213 : Forces 13 101 13 [1,4,0,9,11,7,10,0,3,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step222761 : Forces 13 101 12 [1,4,0,9,11,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316212⟩, True.intro⟩, step316213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316214 : Forces 13 101 13 [1,4,0,9,0,7,10,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step316215 : Forces 13 101 13 [1,4,12,9,0,7,10,11,3,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step316216 : Forces 13 101 13 [1,4,0,9,12,7,10,11,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step316217 : Forces 13 101 13 [1,4,0,9,0,7,10,11,3,12,6,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step222762 : Forces 13 101 12 [1,4,0,9,0,7,10,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316215⟩, True.intro⟩, step316216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222763 : Forces 13 101 12 [1,4,0,9,0,7,10,0,3,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step144454 : Forces 13 101 11 [1,4,0,9,0,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222760⟩, True.intro⟩, step222761⟩, True.intro⟩, True.intro⟩, step222762⟩, True.intro⟩, step222763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222764 : Forces 13 101 12 [1,4,0,9,0,7,0,10,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step316218 : Forces 13 101 13 [1,4,11,9,0,7,0,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step423158 : Forces 13 101 15 [1,4,11,9,12,7,0,10,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423159 : Forces 13 101 15 [1,4,11,9,12,7,14,10,3,0,6,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step423160 : Forces 13 101 15 [1,4,11,9,12,7,0,10,3,14,6,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step385892 : Forces 13 101 14 [1,4,11,9,12,7,0,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step423158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423159⟩, True.intro⟩, True.intro⟩, step423160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316219 : Forces 13 101 13 [1,4,11,9,12,7,0,10,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step385892
  decide +kernel

theorem step316220 : Forces 13 101 13 [1,4,11,9,0,7,12,10,3,0,6,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step316221 : Forces 13 101 13 [1,4,11,9,0,7,0,10,3,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step222765 : Forces 13 101 12 [1,4,11,9,0,7,0,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316219⟩, True.intro⟩, step316220⟩, True.intro⟩, True.intro⟩, step316221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316222 : Forces 13 101 13 [1,4,0,9,11,7,0,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step423161 : Forces 13 101 15 [1,4,12,9,11,7,0,10,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423162 : Forces 13 101 15 [1,4,12,9,11,7,14,10,3,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step423163 : Forces 13 101 15 [1,4,12,9,11,7,0,10,3,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step385893 : Forces 13 101 14 [1,4,12,9,11,7,0,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step423161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423162⟩, True.intro⟩, True.intro⟩, step423163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316223 : Forces 13 101 13 [1,4,12,9,11,7,0,10,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step385893
  decide +kernel

theorem step423164 : Forces 13 101 15 [1,4,0,9,11,7,12,10,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423165 : Forces 13 101 15 [1,4,14,9,11,7,12,10,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step423166 : Forces 13 101 15 [1,4,0,9,11,7,12,10,3,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step385894 : Forces 13 101 14 [1,4,0,9,11,7,12,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step423164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316224 : Forces 13 101 13 [1,4,0,9,11,7,12,10,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step385894
  decide +kernel

theorem step316225 : Forces 13 101 13 [1,4,0,9,11,7,0,10,3,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step222766 : Forces 13 101 12 [1,4,0,9,11,7,0,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316224⟩, True.intro⟩, True.intro⟩, step316225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316226 : Forces 13 101 13 [1,4,0,9,0,7,11,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step316227 : Forces 13 101 13 [1,4,12,9,0,7,11,10,3,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step316228 : Forces 13 101 13 [1,4,0,9,12,7,11,10,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step316229 : Forces 13 101 13 [1,4,0,9,0,7,11,10,3,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step222767 : Forces 13 101 12 [1,4,0,9,0,7,11,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316227⟩, True.intro⟩, step316228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222768 : Forces 13 101 12 [1,4,0,9,0,7,0,10,3,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step144455 : Forces 13 101 11 [1,4,0,9,0,7,0,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step222764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222765⟩, True.intro⟩, step222766⟩, True.intro⟩, step222767⟩, True.intro⟩, True.intro⟩, step222768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144456 : Forces 13 101 11 [1,4,0,9,0,7,0,0,3,10,6,2] [] Required := by
  refine priced 10001 [(455,p 0x65324e61e314824418820c2),(454,p 0x5531ce61e314824318818c2),(1818,p 0x4cf1ce61a29481c318818c2)] ?_
  decide +kernel

theorem step83498 : Forces 13 101 10 [1,4,0,9,0,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144452⟩, True.intro⟩, step144453⟩, True.intro⟩, step144454⟩, step144455⟩, True.intro⟩, step144456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144457 : Forces 13 101 11 [1,4,0,0,9,7,0,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step222769 : Forces 13 101 12 [1,4,10,0,9,7,0,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step316230 : Forces 13 101 13 [1,4,10,11,9,7,0,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step385895 : Forces 13 101 14 [1,4,10,11,9,7,12,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step385896 : Forces 13 101 14 [1,4,10,11,9,7,12,13,3,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step385897 : Forces 13 101 14 [1,4,10,11,9,7,12,0,3,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step316231 : Forces 13 101 13 [1,4,10,11,9,7,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step385895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385896⟩, True.intro⟩, step385897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316232 : Forces 13 101 13 [1,4,10,11,9,7,0,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316233 : Forces 13 101 13 [1,4,10,11,9,7,0,0,3,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step222770 : Forces 13 101 12 [1,4,10,11,9,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316231⟩, step316232⟩, True.intro⟩, step316233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316234 : Forces 13 101 13 [1,4,10,0,9,7,11,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step316235 : Forces 13 101 13 [1,4,10,12,9,7,11,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step316236 : Forces 13 101 13 [1,4,10,0,9,7,11,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316237 : Forces 13 101 13 [1,4,10,0,9,7,11,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step222771 : Forces 13 101 12 [1,4,10,0,9,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316236⟩, True.intro⟩, step316237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222772 : Forces 13 101 12 [1,4,10,0,9,7,0,11,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step222773 : Forces 13 101 12 [1,4,10,0,9,7,0,0,3,11,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step144458 : Forces 13 101 11 [1,4,10,0,9,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222770⟩, True.intro⟩, True.intro⟩, step222771⟩, step222772⟩, True.intro⟩, step222773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222774 : Forces 13 101 12 [1,4,0,10,9,7,0,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step222775 : Forces 13 101 12 [1,4,11,10,9,7,0,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step316238 : Forces 13 101 13 [1,4,0,10,9,7,11,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316239 : Forces 13 101 13 [1,4,12,10,9,7,11,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step316240 : Forces 13 101 13 [1,4,0,10,9,7,11,12,3,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step316241 : Forces 13 101 13 [1,4,0,10,9,7,11,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step222776 : Forces 13 101 12 [1,4,0,10,9,7,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316240⟩, True.intro⟩, step316241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316242 : Forces 13 101 13 [1,4,0,10,9,7,0,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step316243 : Forces 13 101 13 [1,4,12,10,9,7,0,11,3,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step316244 : Forces 13 101 13 [1,4,0,10,9,7,12,11,3,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step316245 : Forces 13 101 13 [1,4,0,10,9,7,0,11,3,12,6,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step222777 : Forces 13 101 12 [1,4,0,10,9,7,0,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316244⟩, True.intro⟩, True.intro⟩, step316245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222778 : Forces 13 101 12 [1,4,0,10,9,7,0,0,3,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step144459 : Forces 13 101 11 [1,4,0,10,9,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222776⟩, step222777⟩, True.intro⟩, step222778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222779 : Forces 13 101 12 [1,4,0,0,9,7,10,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step222780 : Forces 13 101 12 [1,4,11,0,9,7,10,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step316246 : Forces 13 101 13 [1,4,0,11,9,7,10,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316247 : Forces 13 101 13 [1,4,12,11,9,7,10,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step385898 : Forces 13 101 14 [1,4,0,11,9,7,10,12,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385899 : Forces 13 101 14 [1,4,13,11,9,7,10,12,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step385900 : Forces 13 101 14 [1,4,0,11,9,7,10,12,3,13,6,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step316248 : Forces 13 101 13 [1,4,0,11,9,7,10,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step385898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316249 : Forces 13 101 13 [1,4,0,11,9,7,10,0,3,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step222781 : Forces 13 101 12 [1,4,0,11,9,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316248⟩, True.intro⟩, step316249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316250 : Forces 13 101 13 [1,4,0,0,9,7,10,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step316251 : Forces 13 101 13 [1,4,12,0,9,7,10,11,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step316252 : Forces 13 101 13 [1,4,0,12,9,7,10,11,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step316253 : Forces 13 101 13 [1,4,0,0,9,7,10,11,3,12,6,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step222782 : Forces 13 101 12 [1,4,0,0,9,7,10,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316251⟩, step316252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222783 : Forces 13 101 12 [1,4,0,0,9,7,10,0,3,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step144460 : Forces 13 101 11 [1,4,0,0,9,7,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222780⟩, step222781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222782⟩, True.intro⟩, step222783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222784 : Forces 13 101 12 [1,4,0,0,9,7,0,10,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step222785 : Forces 13 101 12 [1,4,11,0,9,7,0,10,3,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step316254 : Forces 13 101 13 [1,4,0,11,9,7,0,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step316255 : Forces 13 101 13 [1,4,12,11,9,7,0,10,3,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step423167 : Forces 13 101 15 [1,4,0,11,9,7,12,10,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423168 : Forces 13 101 15 [1,4,14,11,9,7,12,10,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step423169 : Forces 13 101 15 [1,4,0,11,9,7,12,10,3,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step385901 : Forces 13 101 14 [1,4,0,11,9,7,12,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step423167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316256 : Forces 13 101 13 [1,4,0,11,9,7,12,10,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step385901
  decide +kernel

theorem step316257 : Forces 13 101 13 [1,4,0,11,9,7,0,10,3,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step222786 : Forces 13 101 12 [1,4,0,11,9,7,0,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316256⟩, True.intro⟩, True.intro⟩, step316257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316258 : Forces 13 101 13 [1,4,0,0,9,7,11,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step316259 : Forces 13 101 13 [1,4,12,0,9,7,11,10,3,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step316260 : Forces 13 101 13 [1,4,0,12,9,7,11,10,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step316261 : Forces 13 101 13 [1,4,0,0,9,7,11,10,3,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step222787 : Forces 13 101 12 [1,4,0,0,9,7,11,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316259⟩, step316260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222788 : Forces 13 101 12 [1,4,0,0,9,7,0,10,3,11,6,2] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step144461 : Forces 13 101 11 [1,4,0,0,9,7,0,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step222784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222785⟩, step222786⟩, True.intro⟩, True.intro⟩, step222787⟩, True.intro⟩, True.intro⟩, step222788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144462 : Forces 13 101 11 [1,4,0,0,9,7,0,0,3,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step83499 : Forces 13 101 10 [1,4,0,0,9,7,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144458⟩, step144459⟩, True.intro⟩, True.intro⟩, step144460⟩, step144461⟩, True.intro⟩, step144462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144463 : Forces 13 101 11 [1,4,0,0,0,7,9,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step222789 : Forces 13 101 12 [1,4,10,0,0,7,9,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step316262 : Forces 13 101 13 [1,4,10,11,0,7,9,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step385902 : Forces 13 101 14 [1,4,10,11,12,7,9,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step385903 : Forces 13 101 14 [1,4,10,11,12,7,9,13,3,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step385904 : Forces 13 101 14 [1,4,10,11,12,7,9,0,3,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step316263 : Forces 13 101 13 [1,4,10,11,12,7,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step385902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385903⟩, True.intro⟩, step385904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316264 : Forces 13 101 13 [1,4,10,11,0,7,9,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316265 : Forces 13 101 13 [1,4,10,11,0,7,9,0,3,12,6,2] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step222790 : Forces 13 101 12 [1,4,10,11,0,7,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316263⟩, True.intro⟩, True.intro⟩, step316264⟩, True.intro⟩, step316265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316266 : Forces 13 101 13 [1,4,10,0,11,7,9,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step316267 : Forces 13 101 13 [1,4,10,12,11,7,9,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step316268 : Forces 13 101 13 [1,4,10,0,11,7,9,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316269 : Forces 13 101 13 [1,4,10,0,11,7,9,0,3,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step222791 : Forces 13 101 12 [1,4,10,0,11,7,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316268⟩, True.intro⟩, step316269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222792 : Forces 13 101 12 [1,4,10,0,0,7,9,11,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step222793 : Forces 13 101 12 [1,4,10,0,0,7,9,0,3,11,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step144464 : Forces 13 101 11 [1,4,10,0,0,7,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222790⟩, step222791⟩, True.intro⟩, True.intro⟩, step222792⟩, True.intro⟩, step222793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222794 : Forces 13 101 12 [1,4,0,10,0,7,9,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step222795 : Forces 13 101 12 [1,4,11,10,0,7,9,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step316270 : Forces 13 101 13 [1,4,0,10,11,7,9,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316271 : Forces 13 101 13 [1,4,12,10,11,7,9,0,3,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step316272 : Forces 13 101 13 [1,4,0,10,11,7,9,12,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step316273 : Forces 13 101 13 [1,4,0,10,11,7,9,0,3,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step222796 : Forces 13 101 12 [1,4,0,10,11,7,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316272⟩, True.intro⟩, step316273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316274 : Forces 13 101 13 [1,4,0,10,0,7,9,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step316275 : Forces 13 101 13 [1,4,12,10,0,7,9,11,3,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step385905 : Forces 13 101 14 [1,4,0,10,12,7,9,11,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385906 : Forces 13 101 14 [1,4,13,10,12,7,9,11,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step385907 : Forces 13 101 14 [1,4,0,10,12,7,9,11,3,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step316276 : Forces 13 101 13 [1,4,0,10,12,7,9,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step385905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316277 : Forces 13 101 13 [1,4,0,10,0,7,9,11,3,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step222797 : Forces 13 101 12 [1,4,0,10,0,7,9,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316275⟩, True.intro⟩, step316276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316278 : Forces 13 101 13 [1,4,0,10,0,7,9,0,3,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step316279 : Forces 13 101 13 [1,4,12,10,0,7,9,0,3,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step316280 : Forces 13 101 13 [1,4,0,10,12,7,9,0,3,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step316281 : Forces 13 101 13 [1,4,0,10,0,7,9,12,3,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step222798 : Forces 13 101 12 [1,4,0,10,0,7,9,0,3,11,6,2] [] Required := by
  refine splitGap ?_ step316278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316279⟩, True.intro⟩, step316280⟩, True.intro⟩, True.intro⟩, step316281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144465 : Forces 13 101 11 [1,4,0,10,0,7,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222795⟩, True.intro⟩, step222796⟩, True.intro⟩, True.intro⟩, step222797⟩, True.intro⟩, step222798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222799 : Forces 13 101 12 [1,4,0,0,10,7,9,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step222800 : Forces 13 101 12 [1,4,11,0,10,7,9,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step316282 : Forces 13 101 13 [1,4,0,11,10,7,9,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316283 : Forces 13 101 13 [1,4,12,11,10,7,9,0,3,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step316284 : Forces 13 101 13 [1,4,0,11,10,7,9,12,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step316285 : Forces 13 101 13 [1,4,0,11,10,7,9,0,3,12,6,2] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step222801 : Forces 13 101 12 [1,4,0,11,10,7,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316284⟩, True.intro⟩, step316285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316286 : Forces 13 101 13 [1,4,0,0,10,7,9,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step316287 : Forces 13 101 13 [1,4,12,0,10,7,9,11,3,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step385908 : Forces 13 101 14 [1,4,0,12,10,7,9,11,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385909 : Forces 13 101 14 [1,4,13,12,10,7,9,11,3,0,6,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step385910 : Forces 13 101 14 [1,4,0,12,10,7,9,11,3,13,6,2] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step316288 : Forces 13 101 13 [1,4,0,12,10,7,9,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step385908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316289 : Forces 13 101 13 [1,4,0,0,10,7,9,11,3,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step222802 : Forces 13 101 12 [1,4,0,0,10,7,9,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316287⟩, step316288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222803 : Forces 13 101 12 [1,4,0,0,10,7,9,0,3,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step144466 : Forces 13 101 11 [1,4,0,0,10,7,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222800⟩, step222801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222802⟩, True.intro⟩, step222803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222804 : Forces 13 101 12 [1,4,0,0,0,7,9,10,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step222805 : Forces 13 101 12 [1,4,11,0,0,7,9,10,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step316290 : Forces 13 101 13 [1,4,0,11,0,7,9,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step316291 : Forces 13 101 13 [1,4,12,11,0,7,9,10,3,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step316292 : Forces 13 101 13 [1,4,0,11,12,7,9,10,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step316293 : Forces 13 101 13 [1,4,0,11,0,7,9,10,3,12,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step222806 : Forces 13 101 12 [1,4,0,11,0,7,9,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316291⟩, True.intro⟩, step316292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316294 : Forces 13 101 13 [1,4,0,0,11,7,9,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step316295 : Forces 13 101 13 [1,4,12,0,11,7,9,10,3,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step423170 : Forces 13 101 15 [1,4,0,12,11,7,9,10,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423171 : Forces 13 101 15 [1,4,14,12,11,7,9,10,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step423172 : Forces 13 101 15 [1,4,0,12,11,7,9,10,3,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step385911 : Forces 13 101 14 [1,4,0,12,11,7,9,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step423170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316296 : Forces 13 101 13 [1,4,0,12,11,7,9,10,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step385911
  decide +kernel

theorem step316297 : Forces 13 101 13 [1,4,0,0,11,7,9,10,3,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step222807 : Forces 13 101 12 [1,4,0,0,11,7,9,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316295⟩, step316296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222808 : Forces 13 101 12 [1,4,0,0,0,7,9,10,3,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step144467 : Forces 13 101 11 [1,4,0,0,0,7,9,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step222804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222805⟩, step222806⟩, step222807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144468 : Forces 13 101 11 [1,4,0,0,0,7,9,0,3,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step83500 : Forces 13 101 10 [1,4,0,0,0,7,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144464⟩, step144465⟩, step144466⟩, True.intro⟩, True.intro⟩, step144467⟩, True.intro⟩, step144468⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
