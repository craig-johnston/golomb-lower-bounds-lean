import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40627 : Forces 13 101 9 [1,0,0,7,0,5,0,0,3,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step145331 : Forces 13 101 11 [1,8,0,7,0,5,0,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step224157 : Forces 13 101 12 [1,8,10,7,0,5,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step224158 : Forces 13 101 12 [1,8,10,7,11,5,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step317594 : Forces 13 101 13 [1,8,10,7,0,5,11,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step317595 : Forces 13 101 13 [1,8,10,7,12,5,11,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step317596 : Forces 13 101 13 [1,8,10,7,0,5,11,12,3,0,4,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step317597 : Forces 13 101 13 [1,8,10,7,0,5,11,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step224159 : Forces 13 101 12 [1,8,10,7,0,5,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317595⟩, True.intro⟩, True.intro⟩, step317596⟩, True.intro⟩, step317597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317598 : Forces 13 101 13 [1,8,10,7,0,5,0,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step317599 : Forces 13 101 13 [1,8,10,7,12,5,0,11,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step317600 : Forces 13 101 13 [1,8,10,7,0,5,12,11,3,0,4,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step317601 : Forces 13 101 13 [1,8,10,7,0,5,0,11,3,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step224160 : Forces 13 101 12 [1,8,10,7,0,5,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317599⟩, True.intro⟩, step317600⟩, True.intro⟩, True.intro⟩, step317601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224161 : Forces 13 101 12 [1,8,10,7,0,5,0,0,3,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step145332 : Forces 13 101 11 [1,8,10,7,0,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224158⟩, True.intro⟩, step224159⟩, step224160⟩, True.intro⟩, step224161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224162 : Forces 13 101 12 [1,8,0,7,10,5,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step224163 : Forces 13 101 12 [1,8,11,7,10,5,0,0,3,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x19314932992730939439c8),(417,p 0xc98a4933c739839ca)] ?_
  decide +kernel

theorem step317602 : Forces 13 101 13 [1,8,0,7,10,5,11,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317603 : Forces 13 101 13 [1,8,12,7,10,5,11,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step317604 : Forces 13 101 13 [1,8,0,7,10,5,11,12,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step317605 : Forces 13 101 13 [1,8,0,7,10,5,11,0,3,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step224164 : Forces 13 101 12 [1,8,0,7,10,5,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317604⟩, True.intro⟩, step317605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317606 : Forces 13 101 13 [1,8,0,7,10,5,0,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step317607 : Forces 13 101 13 [1,8,12,7,10,5,0,11,3,0,4,2] [] Required := by
  refine priced 33 [(1,p 0xc98a48c520992730939439c8),(3,p 0x64c5245a904c939839ca)] ?_
  decide +kernel

theorem step317608 : Forces 13 101 13 [1,8,0,7,10,5,12,11,3,0,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step317609 : Forces 13 101 13 [1,8,0,7,10,5,0,11,3,12,4,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step224165 : Forces 13 101 12 [1,8,0,7,10,5,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317608⟩, True.intro⟩, True.intro⟩, step317609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224166 : Forces 13 101 12 [1,8,0,7,10,5,0,0,3,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step145333 : Forces 13 101 11 [1,8,0,7,10,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224164⟩, step224165⟩, True.intro⟩, step224166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224167 : Forces 13 101 12 [1,8,0,7,0,5,10,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step317610 : Forces 13 101 13 [1,8,11,7,0,5,10,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step317611 : Forces 13 101 13 [1,8,11,7,12,5,10,0,3,0,4,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step317612 : Forces 13 101 13 [1,8,11,7,0,5,10,12,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step317613 : Forces 13 101 13 [1,8,11,7,0,5,10,0,3,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step224168 : Forces 13 101 12 [1,8,11,7,0,5,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317611⟩, True.intro⟩, True.intro⟩, step317612⟩, True.intro⟩, step317613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317614 : Forces 13 101 13 [1,8,0,7,11,5,10,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317615 : Forces 13 101 13 [1,8,12,7,11,5,10,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step317616 : Forces 13 101 13 [1,8,0,7,11,5,10,12,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step317617 : Forces 13 101 13 [1,8,0,7,11,5,10,0,3,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step224169 : Forces 13 101 12 [1,8,0,7,11,5,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317616⟩, True.intro⟩, step317617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317618 : Forces 13 101 13 [1,8,0,7,0,5,10,11,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step317619 : Forces 13 101 13 [1,8,12,7,0,5,10,11,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step317620 : Forces 13 101 13 [1,8,0,7,12,5,10,11,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step317621 : Forces 13 101 13 [1,8,0,7,0,5,10,11,3,12,4,2] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step224170 : Forces 13 101 12 [1,8,0,7,0,5,10,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step317618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317619⟩, True.intro⟩, step317620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224171 : Forces 13 101 12 [1,8,0,7,0,5,10,0,3,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step145334 : Forces 13 101 11 [1,8,0,7,0,5,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224168⟩, True.intro⟩, step224169⟩, True.intro⟩, True.intro⟩, step224170⟩, True.intro⟩, step224171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224172 : Forces 13 101 12 [1,8,0,7,0,5,0,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step317622 : Forces 13 101 13 [1,8,11,7,0,5,0,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step317623 : Forces 13 101 13 [1,8,11,7,12,5,0,10,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step317624 : Forces 13 101 13 [1,8,11,7,0,5,12,10,3,0,4,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step317625 : Forces 13 101 13 [1,8,11,7,0,5,0,10,3,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step224173 : Forces 13 101 12 [1,8,11,7,0,5,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317623⟩, True.intro⟩, step317624⟩, True.intro⟩, True.intro⟩, step317625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317626 : Forces 13 101 13 [1,8,0,7,11,5,0,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step317627 : Forces 13 101 13 [1,8,12,7,11,5,0,10,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step317628 : Forces 13 101 13 [1,8,0,7,11,5,12,10,3,0,4,2] [] Required := by
  refine priced 10000 [(179,p 0xc98a48c520528e34618830c2),(535,p 0xc98a48c520528e34518828c2),(179,p 0x64c524629034518828c2),(178,p 0x64c524529024318818c2)] ?_
  decide +kernel

theorem step317629 : Forces 13 101 13 [1,8,0,7,11,5,0,10,3,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step224174 : Forces 13 101 12 [1,8,0,7,11,5,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317628⟩, True.intro⟩, True.intro⟩, step317629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317630 : Forces 13 101 13 [1,8,0,7,0,5,11,10,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step317631 : Forces 13 101 13 [1,8,12,7,0,5,11,10,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step317632 : Forces 13 101 13 [1,8,0,7,12,5,11,10,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step317633 : Forces 13 101 13 [1,8,0,7,0,5,11,10,3,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step224175 : Forces 13 101 12 [1,8,0,7,0,5,11,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step317630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317631⟩, True.intro⟩, step317632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224176 : Forces 13 101 12 [1,8,0,7,0,5,0,10,3,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step145335 : Forces 13 101 11 [1,8,0,7,0,5,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step224172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224173⟩, True.intro⟩, step224174⟩, True.intro⟩, step224175⟩, True.intro⟩, True.intro⟩, step224176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145336 : Forces 13 101 11 [1,8,0,7,0,5,0,0,3,10,4,2] [] Required := by
  refine priced 10000 [(526,p 0x65324e61e39482c418820c2),(1053,p 0x5531ce61e314824418820c2),(526,p 0x739c294a)] ?_
  decide +kernel

theorem step84306 : Forces 13 101 10 [1,8,0,7,0,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145332⟩, True.intro⟩, step145333⟩, True.intro⟩, step145334⟩, step145335⟩, True.intro⟩, step145336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40628 : Forces 13 101 9 [1,8,0,7,0,5,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step84306
  decide +kernel

theorem step40629 : Forces 13 101 9 [1,0,8,7,0,5,0,0,3,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x32629255324e61e314818a3122082)] ?_
  decide +kernel

theorem step84307 : Forces 13 101 10 [1,0,0,7,8,5,0,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step224177 : Forces 13 101 12 [1,9,0,7,8,5,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step224178 : Forces 13 101 12 [1,9,11,7,8,5,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 6 20 ?_
  decide +kernel

theorem step317634 : Forces 13 101 13 [1,9,0,7,8,5,11,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317635 : Forces 13 101 13 [1,9,12,7,8,5,11,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step317636 : Forces 13 101 13 [1,9,0,7,8,5,11,12,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step317637 : Forces 13 101 13 [1,9,0,7,8,5,11,0,3,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step224179 : Forces 13 101 12 [1,9,0,7,8,5,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317636⟩, True.intro⟩, step317637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224180 : Forces 13 101 12 [1,9,0,7,8,5,0,11,3,0,4,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939439c834518828c2),(541,p 0xc98a48c520992730839439c834518828c2),(270,p 0xc98a48c520992730739439c82c418820c2)] ?_
  decide +kernel

theorem step224181 : Forces 13 101 12 [1,9,0,7,8,5,0,0,3,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step145337 : Forces 13 101 11 [1,9,0,7,8,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224179⟩, step224180⟩, True.intro⟩, step224181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84308 : Forces 13 101 10 [1,9,0,7,8,5,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145337
  decide +kernel

theorem step84309 : Forces 13 101 10 [1,0,9,7,8,5,0,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step84310 : Forces 13 101 10 [1,0,0,7,8,5,9,0,3,0,4,2] [] Required := by
  refine priced 10001 [(345,p 0x19314932620e290612828941079a3082),(766,p 0x64c52499283884185922082),(153,p 0xc98a48942038a1082)] ?_
  decide +kernel

theorem step84311 : Forces 13 101 10 [1,0,0,7,8,5,0,9,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61072873905962882)] ?_
  decide +kernel

theorem step84312 : Forces 13 101 10 [1,0,0,7,8,5,0,0,3,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step40630 : Forces 13 101 9 [1,0,0,7,8,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84308⟩, step84309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84310⟩, step84311⟩, True.intro⟩, step84312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40631 : Forces 13 101 9 [1,0,0,7,0,5,8,0,3,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step40632 : Forces 13 101 9 [1,0,0,7,0,5,0,8,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc4472906922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step40633 : Forces 13 101 9 [1,0,0,7,0,5,0,0,3,8,4,2] [] Required := by
  refine priced 10000 [(140,p 0xca649cc3c72906962882),(541,p 0xca649cc3c72905922082),(141,p 0xaa641cc3c62905922082),(461,p 0x9a641cc3c62904922082),(140,p 0x99e39cc3c62904922082),(80,p 0x99e39cc3c629038a1082),(140,p 0x99e39cc34629038a1082)] ?_
  decide +kernel

theorem step18349 : Forces 13 101 8 [1,0,0,7,0,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step40627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40628⟩, step40629⟩, True.intro⟩, step40630⟩, True.intro⟩, step40631⟩, step40632⟩, True.intro⟩, step40633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40634 : Forces 13 101 9 [1,0,0,0,7,5,0,0,3,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step145338 : Forces 13 101 11 [1,8,0,0,7,5,0,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step224182 : Forces 13 101 12 [1,8,10,0,7,5,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step224183 : Forces 13 101 12 [1,8,10,11,7,5,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step386706 : Forces 13 101 14 [1,8,10,0,7,5,11,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386707 : Forces 13 101 14 [1,8,10,13,7,5,11,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step386708 : Forces 13 101 14 [1,8,10,0,7,5,11,13,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step386709 : Forces 13 101 14 [1,8,10,0,7,5,11,0,3,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step317638 : Forces 13 101 13 [1,8,10,0,7,5,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386708⟩, True.intro⟩, step386709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224184 : Forces 13 101 12 [1,8,10,0,7,5,11,0,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step317638
  decide +kernel

theorem step386710 : Forces 13 101 14 [1,8,10,0,7,5,0,11,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step386711 : Forces 13 101 14 [1,8,10,13,7,5,0,11,3,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step386712 : Forces 13 101 14 [1,8,10,0,7,5,13,11,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step386713 : Forces 13 101 14 [1,8,10,0,7,5,0,11,3,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step317639 : Forces 13 101 13 [1,8,10,0,7,5,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step386710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386711⟩, True.intro⟩, True.intro⟩, step386712⟩, True.intro⟩, True.intro⟩, step386713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224185 : Forces 13 101 12 [1,8,10,0,7,5,0,11,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step317639
  decide +kernel

theorem step224186 : Forces 13 101 12 [1,8,10,0,7,5,0,0,3,11,4,2] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step145339 : Forces 13 101 11 [1,8,10,0,7,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224183⟩, True.intro⟩, True.intro⟩, step224184⟩, step224185⟩, True.intro⟩, step224186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224187 : Forces 13 101 12 [1,8,0,10,7,5,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step224188 : Forces 13 101 12 [1,8,11,10,7,5,0,0,3,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x19314932992730939439c8),(417,p 0xc98a4933c739839ca)] ?_
  decide +kernel

theorem step386714 : Forces 13 101 14 [1,8,0,10,7,5,11,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386715 : Forces 13 101 14 [1,8,13,10,7,5,11,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step386716 : Forces 13 101 14 [1,8,0,10,7,5,11,13,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step386717 : Forces 13 101 14 [1,8,0,10,7,5,11,0,3,13,4,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step317640 : Forces 13 101 13 [1,8,0,10,7,5,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386716⟩, True.intro⟩, step386717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224189 : Forces 13 101 12 [1,8,0,10,7,5,11,0,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step317640
  decide +kernel

theorem step386718 : Forces 13 101 14 [1,8,0,10,7,5,0,11,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step386719 : Forces 13 101 14 [1,8,13,10,7,5,0,11,3,0,4,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step386720 : Forces 13 101 14 [1,8,0,10,7,5,13,11,3,0,4,2] [] Required := by
  refine priced 10000 [(278,p 0x64c524629034618830c2),(833,p 0x64c524629034418820c2)] ?_
  decide +kernel

theorem step386721 : Forces 13 101 14 [1,8,0,10,7,5,0,11,3,13,4,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step317641 : Forces 13 101 13 [1,8,0,10,7,5,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step386718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386720⟩, True.intro⟩, True.intro⟩, step386721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224190 : Forces 13 101 12 [1,8,0,10,7,5,0,11,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step317641
  decide +kernel

theorem step224191 : Forces 13 101 12 [1,8,0,10,7,5,0,0,3,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step145340 : Forces 13 101 11 [1,8,0,10,7,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224189⟩, step224190⟩, True.intro⟩, step224191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224192 : Forces 13 101 12 [1,8,0,0,7,5,10,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step386722 : Forces 13 101 14 [1,8,11,0,7,5,10,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386723 : Forces 13 101 14 [1,8,11,13,7,5,10,0,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step423573 : Forces 13 101 15 [1,8,11,0,7,5,10,13,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423574 : Forces 13 101 15 [1,8,11,14,7,5,10,13,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step423575 : Forces 13 101 15 [1,8,11,0,7,5,10,13,3,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step386724 : Forces 13 101 14 [1,8,11,0,7,5,10,13,3,0,4,2] [] Required := by
  refine splitGap ?_ step423573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386725 : Forces 13 101 14 [1,8,11,0,7,5,10,0,3,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step317642 : Forces 13 101 13 [1,8,11,0,7,5,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386724⟩, True.intro⟩, step386725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224193 : Forces 13 101 12 [1,8,11,0,7,5,10,0,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step317642
  decide +kernel

theorem step386726 : Forces 13 101 14 [1,8,0,11,7,5,10,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386727 : Forces 13 101 14 [1,8,13,11,7,5,10,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step386728 : Forces 13 101 14 [1,8,0,11,7,5,10,13,3,0,4,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step386729 : Forces 13 101 14 [1,8,0,11,7,5,10,0,3,13,4,2] [] Required := by
  refine collision 4 7 8 12 22 ?_
  decide +kernel

theorem step317643 : Forces 13 101 13 [1,8,0,11,7,5,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386728⟩, True.intro⟩, step386729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224194 : Forces 13 101 12 [1,8,0,11,7,5,10,0,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step317643
  decide +kernel

theorem step224195 : Forces 13 101 12 [1,8,0,0,7,5,10,11,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f34418820c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step224196 : Forces 13 101 12 [1,8,0,0,7,5,10,0,3,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step145341 : Forces 13 101 11 [1,8,0,0,7,5,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224193⟩, step224194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224195⟩, True.intro⟩, step224196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224197 : Forces 13 101 12 [1,8,0,0,7,5,0,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step423576 : Forces 13 101 15 [1,8,11,0,7,5,0,10,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step440832 : Forces 13 101 16 [1,8,11,14,7,5,0,10,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step440833 : Forces 13 101 16 [1,8,11,14,7,5,15,10,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step440834 : Forces 13 101 16 [1,8,11,14,7,5,0,10,3,15,4,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step423577 : Forces 13 101 15 [1,8,11,14,7,5,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step440832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440833⟩, True.intro⟩, True.intro⟩, step440834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423578 : Forces 13 101 15 [1,8,11,0,7,5,14,10,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step423579 : Forces 13 101 15 [1,8,11,0,7,5,0,10,3,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step386730 : Forces 13 101 14 [1,8,11,0,7,5,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step423576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423577⟩, True.intro⟩, True.intro⟩, step423578⟩, True.intro⟩, True.intro⟩, step423579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317644 : Forces 13 101 13 [1,8,11,0,7,5,0,10,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step386730
  decide +kernel

theorem step224198 : Forces 13 101 12 [1,8,11,0,7,5,0,10,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step317644
  decide +kernel

theorem step224199 : Forces 13 101 12 [1,8,0,11,7,5,0,10,3,0,4,2] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c834518828c2),(370,p 0x64c52462904c939839ca2c418820c2)] ?_
  decide +kernel

theorem step224200 : Forces 13 101 12 [1,8,0,0,7,5,11,10,3,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f34518828c2),(454,p 0x326292314814a38f34518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step224201 : Forces 13 101 12 [1,8,0,0,7,5,0,10,3,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step145342 : Forces 13 101 11 [1,8,0,0,7,5,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step224197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224198⟩, step224199⟩, True.intro⟩, True.intro⟩, step224200⟩, True.intro⟩, True.intro⟩, step224201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145343 : Forces 13 101 11 [1,8,0,0,7,5,0,0,3,10,4,2] [] Required := by
  refine priced 9999 [(1176,p 0x5531ce60e728d24318818c2),(589,p 0x54f1ce60e728d1c318818c2),(588,p 0x4cf1ce60e728d1c318818c2),(588,p 0x98e738d1c318818c2)] ?_
  decide +kernel

theorem step84313 : Forces 13 101 10 [1,8,0,0,7,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145339⟩, step145340⟩, True.intro⟩, True.intro⟩, step145341⟩, step145342⟩, True.intro⟩, step145343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40635 : Forces 13 101 9 [1,8,0,0,7,5,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step84313
  decide +kernel

theorem step84314 : Forces 13 101 10 [1,0,8,0,7,5,0,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step224202 : Forces 13 101 12 [1,9,8,0,7,5,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step224203 : Forces 13 101 12 [1,9,8,11,7,5,0,0,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step386731 : Forces 13 101 14 [1,9,8,0,7,5,11,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386732 : Forces 13 101 14 [1,9,8,13,7,5,11,0,3,0,4,2] [] Required := by
  refine priced 10002 [(441,p 0x64c524c9283894184a0a),(147,p 0x32629264941c4a0c),(687,p 0x3262924c941c420c),(49,p 0x64c5244a10),(147,p 0x54a5244a10)] ?_
  decide +kernel

theorem step386733 : Forces 13 101 14 [1,9,8,0,7,5,11,13,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step386734 : Forces 13 101 14 [1,9,8,0,7,5,11,0,3,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step317645 : Forces 13 101 13 [1,9,8,0,7,5,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386733⟩, True.intro⟩, step386734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224204 : Forces 13 101 12 [1,9,8,0,7,5,11,0,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step317645
  decide +kernel

theorem step386735 : Forces 13 101 14 [1,9,8,0,7,5,0,11,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step386736 : Forces 13 101 14 [1,9,8,13,7,5,0,11,3,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step386737 : Forces 13 101 14 [1,9,8,0,7,5,13,11,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step386738 : Forces 13 101 14 [1,9,8,0,7,5,0,11,3,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step317646 : Forces 13 101 13 [1,9,8,0,7,5,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step386735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386736⟩, True.intro⟩, True.intro⟩, step386737⟩, True.intro⟩, True.intro⟩, step386738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224205 : Forces 13 101 12 [1,9,8,0,7,5,0,11,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step317646
  decide +kernel

theorem step224206 : Forces 13 101 12 [1,9,8,0,7,5,0,0,3,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step145344 : Forces 13 101 11 [1,9,8,0,7,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224203⟩, True.intro⟩, True.intro⟩, step224204⟩, step224205⟩, True.intro⟩, step224206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84315 : Forces 13 101 10 [1,9,8,0,7,5,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145344
  decide +kernel

theorem step84316 : Forces 13 101 10 [1,0,8,9,7,5,0,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step145345 : Forces 13 101 11 [1,0,8,0,7,5,9,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step386739 : Forces 13 101 14 [1,10,8,0,7,5,9,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386740 : Forces 13 101 14 [1,10,8,13,7,5,9,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step440835 : Forces 13 101 16 [1,10,8,0,7,5,9,13,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440836 : Forces 13 101 16 [1,10,8,15,7,5,9,13,3,0,4,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step440837 : Forces 13 101 16 [1,10,8,0,7,5,9,13,3,15,4,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step423580 : Forces 13 101 15 [1,10,8,0,7,5,9,13,3,0,4,2] [] Required := by
  refine splitGap ?_ step440835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386741 : Forces 13 101 14 [1,10,8,0,7,5,9,13,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step423580
  decide +kernel

theorem step386742 : Forces 13 101 14 [1,10,8,0,7,5,9,0,3,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step317647 : Forces 13 101 13 [1,10,8,0,7,5,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386741⟩, True.intro⟩, step386742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224207 : Forces 13 101 12 [1,10,8,0,7,5,9,0,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step317647
  decide +kernel

theorem step145346 : Forces 13 101 11 [1,10,8,0,7,5,9,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step224207
  decide +kernel

theorem step145347 : Forces 13 101 11 [1,0,8,10,7,5,9,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step145348 : Forces 13 101 11 [1,0,8,0,7,5,9,10,3,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step145349 : Forces 13 101 11 [1,0,8,0,7,5,9,0,3,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step84317 : Forces 13 101 10 [1,0,8,0,7,5,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145346⟩, True.intro⟩, step145347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145348⟩, True.intro⟩, step145349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84318 : Forces 13 101 10 [1,0,8,0,7,5,0,9,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step84319 : Forces 13 101 10 [1,0,8,0,7,5,0,0,3,9,4,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step40636 : Forces 13 101 9 [1,0,8,0,7,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84315⟩, True.intro⟩, step84316⟩, True.intro⟩, True.intro⟩, step84317⟩, step84318⟩, True.intro⟩, step84319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84320 : Forces 13 101 10 [1,0,0,8,7,5,0,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step224208 : Forces 13 101 12 [1,9,0,8,7,5,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step224209 : Forces 13 101 12 [1,9,11,8,7,5,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 6 20 ?_
  decide +kernel

theorem step386743 : Forces 13 101 14 [1,9,0,8,7,5,11,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386744 : Forces 13 101 14 [1,9,13,8,7,5,11,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step386745 : Forces 13 101 14 [1,9,0,8,7,5,11,13,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step386746 : Forces 13 101 14 [1,9,0,8,7,5,11,0,3,13,4,2] [] Required := by
  refine collision 3 6 8 11 20 ?_
  decide +kernel

theorem step317648 : Forces 13 101 13 [1,9,0,8,7,5,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386745⟩, True.intro⟩, step386746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224210 : Forces 13 101 12 [1,9,0,8,7,5,11,0,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step317648
  decide +kernel

theorem step224211 : Forces 13 101 12 [1,9,0,8,7,5,0,11,3,0,4,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939439c834518828c2),(541,p 0xc98a48c520992730839439c834518828c2),(270,p 0xc98a48c520992730739439c82c418820c2)] ?_
  decide +kernel

theorem step224212 : Forces 13 101 12 [1,9,0,8,7,5,0,0,3,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step145350 : Forces 13 101 11 [1,9,0,8,7,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224210⟩, step224211⟩, True.intro⟩, step224212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84321 : Forces 13 101 10 [1,9,0,8,7,5,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145350
  decide +kernel

theorem step84322 : Forces 13 101 10 [1,0,9,8,7,5,0,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step84323 : Forces 13 101 10 [1,0,0,8,7,5,9,0,3,0,4,2] [] Required := by
  refine priced 10001 [(345,p 0x19314932620e290612828941079a3082),(766,p 0x64c52499283884185922082),(153,p 0xc98a48942038a1082)] ?_
  decide +kernel

theorem step84324 : Forces 13 101 10 [1,0,0,8,7,5,0,9,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step84325 : Forces 13 101 10 [1,0,0,8,7,5,0,0,3,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step40637 : Forces 13 101 9 [1,0,0,8,7,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84321⟩, step84322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84323⟩, step84324⟩, True.intro⟩, step84325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84326 : Forces 13 101 10 [1,0,0,0,7,5,8,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step224213 : Forces 13 101 12 [1,9,0,0,7,5,8,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step224214 : Forces 13 101 12 [1,9,11,0,7,5,8,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step423581 : Forces 13 101 15 [1,9,0,11,7,5,8,0,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step423582 : Forces 13 101 15 [1,9,14,11,7,5,8,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 6 23 ?_
  decide +kernel

theorem step423583 : Forces 13 101 15 [1,9,0,11,7,5,8,14,3,0,4,2] [] Required := by
  refine priced 10002 [(370,p 0x326292314818a38c518528a3c718838c2),(371,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step423584 : Forces 13 101 15 [1,9,0,11,7,5,8,0,3,14,4,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step386747 : Forces 13 101 14 [1,9,0,11,7,5,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step423581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423583⟩, True.intro⟩, step423584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317649 : Forces 13 101 13 [1,9,0,11,7,5,8,0,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step386747
  decide +kernel

theorem step224215 : Forces 13 101 12 [1,9,0,11,7,5,8,0,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step317649
  decide +kernel

theorem step224216 : Forces 13 101 12 [1,9,0,0,7,5,8,11,3,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f34518828c2),(454,p 0x326292314814a38f34518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step224217 : Forces 13 101 12 [1,9,0,0,7,5,8,0,3,11,4,2] [] Required := by
  refine collision 4 7 8 12 20 ?_
  decide +kernel

theorem step145351 : Forces 13 101 11 [1,9,0,0,7,5,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224214⟩, step224215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224216⟩, True.intro⟩, step224217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84327 : Forces 13 101 10 [1,9,0,0,7,5,8,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145351
  decide +kernel

theorem step145352 : Forces 13 101 11 [1,0,9,0,7,5,8,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step145353 : Forces 13 101 11 [1,10,9,0,7,5,8,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step145354 : Forces 13 101 11 [1,0,9,10,7,5,8,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step145355 : Forces 13 101 11 [1,0,9,0,7,5,8,10,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step145356 : Forces 13 101 11 [1,0,9,0,7,5,8,0,3,10,4,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step84328 : Forces 13 101 10 [1,0,9,0,7,5,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145353⟩, True.intro⟩, step145354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145355⟩, True.intro⟩, step145356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84329 : Forces 13 101 10 [1,0,0,9,7,5,8,0,3,0,4,2] [] Required := by
  refine priced 10001 [(345,p 0x19314932620e290612828941079a3082),(766,p 0x64c52499283884185922082),(153,p 0xc98a48942038a1082)] ?_
  decide +kernel

theorem step84330 : Forces 13 101 10 [1,0,0,0,7,5,8,9,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step84331 : Forces 13 101 10 [1,0,0,0,7,5,8,0,3,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step40638 : Forces 13 101 9 [1,0,0,0,7,5,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84327⟩, step84328⟩, step84329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84330⟩, True.intro⟩, step84331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40639 : Forces 13 101 9 [1,0,0,0,7,5,0,8,3,0,4,2] [] Required := by
  refine priced 9999 [(622,p 0x32629231482649cc24e51e6962882),(400,p 0x32629231482649cc24e51a5922082),(89,p 0x64c524629020e71a48e1882),(622,p 0x38a1082)] ?_
  decide +kernel

theorem step40640 : Forces 13 101 9 [1,0,0,0,7,5,0,0,3,8,4,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step18350 : Forces 13 101 8 [1,0,0,0,7,5,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step40634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40635⟩, step40636⟩, step40637⟩, True.intro⟩, True.intro⟩, step40638⟩, step40639⟩, True.intro⟩, step40640⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
