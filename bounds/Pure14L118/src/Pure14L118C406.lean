import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17288 : Forces 14 118 10 [1,3,0,6,0,0,0,0,8,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step17289 : Forces 14 118 10 [1,3,9,6,0,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x1b54a5249a279a2948)] ?_
  decide +kernel

theorem step31616 : Forces 14 118 11 [1,3,0,6,9,0,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398834518828c2),(2,p 0xdb65292553447314318824418820c2),(2,p 0x1b294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step31617 : Forces 14 118 11 [1,3,10,6,9,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step58200 : Forces 14 118 12 [1,3,0,6,9,10,0,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c834518828c2),(2,p 0x36d94a4954c839839ca24418820c2),(2,p 0x6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step58201 : Forces 14 118 12 [1,3,11,6,9,10,0,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step99746 : Forces 14 118 13 [1,3,0,6,9,10,11,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step99747 : Forces 14 118 13 [1,3,12,6,9,10,11,0,8,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step99748 : Forces 14 118 13 [1,3,0,6,9,10,11,12,8,0,0,5,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520528e34618830c2),(416,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step99749 : Forces 14 118 13 [1,3,0,6,9,10,11,0,8,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step99750 : Forces 14 118 13 [1,3,0,6,9,10,11,0,8,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step58202 : Forces 14 118 12 [1,3,0,6,9,10,11,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step99746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99748⟩, True.intro⟩, step99749⟩, step99750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58203 : Forces 14 118 12 [1,3,0,6,9,10,0,11,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step58204 : Forces 14 118 12 [1,3,0,6,9,10,0,0,8,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step99751 : Forces 14 118 13 [1,3,0,6,9,10,0,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step99752 : Forces 14 118 13 [1,3,12,6,9,10,0,0,8,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step140620 : Forces 14 118 14 [1,3,0,6,9,10,12,0,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step140621 : Forces 14 118 14 [1,3,13,6,9,10,12,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140622 : Forces 14 118 14 [1,3,0,6,9,10,12,13,8,0,11,5,2] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step140623 : Forces 14 118 14 [1,3,0,6,9,10,12,0,8,13,11,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step99753 : Forces 14 118 13 [1,3,0,6,9,10,12,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step140620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140622⟩, True.intro⟩, step140623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140624 : Forces 14 118 14 [1,3,0,6,9,10,0,12,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step140625 : Forces 14 118 14 [1,3,13,6,9,10,0,12,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140626 : Forces 14 118 14 [1,3,0,6,9,10,13,12,8,0,11,5,2] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step140627 : Forces 14 118 14 [1,3,0,6,9,10,0,12,8,13,11,5,2] [] Required := by
  refine priced 12 [(1,p 0xa92730839441c834618830c2)] ?_
  decide +kernel

theorem step99754 : Forces 14 118 13 [1,3,0,6,9,10,0,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step140624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140626⟩, True.intro⟩, True.intro⟩, step140627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99755 : Forces 14 118 13 [1,3,0,6,9,10,0,0,8,12,11,5,2] [] Required := by
  refine priced 10 [(1,p 0x2ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step58205 : Forces 14 118 12 [1,3,0,6,9,10,0,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step99751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99753⟩, step99754⟩, True.intro⟩, step99755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31618 : Forces 14 118 11 [1,3,0,6,9,10,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step58200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58202⟩, step58203⟩, True.intro⟩, step58204⟩, step58205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58206 : Forces 14 118 12 [1,3,0,6,9,0,10,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step58207 : Forces 14 118 12 [1,3,11,6,9,0,10,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step99756 : Forces 14 118 13 [1,3,0,6,9,11,10,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step99757 : Forces 14 118 13 [1,3,12,6,9,11,10,0,8,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step99758 : Forces 14 118 13 [1,3,0,6,9,11,10,12,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step99759 : Forces 14 118 13 [1,3,0,6,9,11,10,0,8,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step140628 : Forces 14 118 14 [1,3,0,6,9,11,10,0,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step140629 : Forces 14 118 14 [1,3,13,6,9,11,10,0,8,0,12,5,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step140630 : Forces 14 118 14 [1,3,0,6,9,11,10,13,8,0,12,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step140631 : Forces 14 118 14 [1,3,0,6,9,11,10,0,8,13,12,5,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step99760 : Forces 14 118 13 [1,3,0,6,9,11,10,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step140628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140630⟩, True.intro⟩, step140631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58208 : Forces 14 118 12 [1,3,0,6,9,11,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step99756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99758⟩, True.intro⟩, step99759⟩, step99760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99761 : Forces 14 118 13 [1,3,0,6,9,0,10,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step99762 : Forces 14 118 13 [1,3,12,6,9,0,10,11,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step99763 : Forces 14 118 13 [1,3,0,6,9,12,10,11,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step99764 : Forces 14 118 13 [1,3,0,6,9,0,10,11,8,12,0,5,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a45ad04c8314418834518828c2),(1,p 0xd9ab50d5a45ad04c831439882c518828c2),(1,p 0x6cd5a862d244831439882c518828c2)] ?_
  decide +kernel

theorem step99765 : Forces 14 118 13 [1,3,0,6,9,0,10,11,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58209 : Forces 14 118 12 [1,3,0,6,9,0,10,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step99761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99762⟩, True.intro⟩, True.intro⟩, step99763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99764⟩, step99765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58210 : Forces 14 118 12 [1,3,0,6,9,0,10,0,8,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step99766 : Forces 14 118 13 [1,3,0,6,9,0,10,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step99767 : Forces 14 118 13 [1,3,12,6,9,0,10,0,8,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step140632 : Forces 14 118 14 [1,3,0,6,9,12,10,0,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step140633 : Forces 14 118 14 [1,3,13,6,9,12,10,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140634 : Forces 14 118 14 [1,3,0,6,9,12,10,13,8,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step140635 : Forces 14 118 14 [1,3,0,6,9,12,10,0,8,13,11,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step99768 : Forces 14 118 13 [1,3,0,6,9,12,10,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step140632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140634⟩, True.intro⟩, step140635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140636 : Forces 14 118 14 [1,3,0,6,9,0,10,12,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140637 : Forces 14 118 14 [1,3,13,6,9,0,10,12,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140638 : Forces 14 118 14 [1,3,0,6,9,13,10,12,8,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step140639 : Forces 14 118 14 [1,3,0,6,9,0,10,12,8,13,11,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step99769 : Forces 14 118 13 [1,3,0,6,9,0,10,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step140636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140637⟩, True.intro⟩, True.intro⟩, step140638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99770 : Forces 14 118 13 [1,3,0,6,9,0,10,0,8,12,11,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step58211 : Forces 14 118 12 [1,3,0,6,9,0,10,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step99766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99767⟩, True.intro⟩, True.intro⟩, step99768⟩, True.intro⟩, step99769⟩, True.intro⟩, step99770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31619 : Forces 14 118 11 [1,3,0,6,9,0,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step58206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58207⟩, True.intro⟩, True.intro⟩, step58208⟩, True.intro⟩, step58209⟩, True.intro⟩, step58210⟩, step58211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58212 : Forces 14 118 12 [1,3,0,6,9,0,0,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step58213 : Forces 14 118 12 [1,3,11,6,9,0,0,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step58214 : Forces 14 118 12 [1,3,0,6,9,11,0,10,8,0,0,5,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step99771 : Forces 14 118 13 [1,3,0,6,9,0,11,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step99772 : Forces 14 118 13 [1,3,12,6,9,0,11,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step99773 : Forces 14 118 13 [1,3,0,6,9,12,11,10,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step99774 : Forces 14 118 13 [1,3,0,6,9,0,11,10,8,12,0,5,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a45ad04c8314418834518828c2),(1,p 0xd9ab50d5a45ad04c831439882c518828c2),(1,p 0x6cd5a862d244831439882c518828c2)] ?_
  decide +kernel

theorem step140640 : Forces 14 118 14 [1,3,0,6,9,0,11,10,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140641 : Forces 14 118 14 [1,3,13,6,9,0,11,10,8,0,12,5,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step165253 : Forces 14 118 15 [1,3,0,6,9,13,11,10,8,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step165254 : Forces 14 118 15 [1,3,14,6,9,13,11,10,8,0,12,5,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step165255 : Forces 14 118 15 [1,3,0,6,9,13,11,10,8,14,12,5,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step140642 : Forces 14 118 14 [1,3,0,6,9,13,11,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step165253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140643 : Forces 14 118 14 [1,3,0,6,9,0,11,10,8,13,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step99775 : Forces 14 118 13 [1,3,0,6,9,0,11,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step140640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140641⟩, True.intro⟩, True.intro⟩, step140642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58215 : Forces 14 118 12 [1,3,0,6,9,0,11,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step99771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99772⟩, True.intro⟩, True.intro⟩, step99773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99774⟩, step99775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58216 : Forces 14 118 12 [1,3,0,6,9,0,0,10,8,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step58217 : Forces 14 118 12 [1,3,0,6,9,0,0,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step31620 : Forces 14 118 11 [1,3,0,6,9,0,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step58212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58213⟩, True.intro⟩, True.intro⟩, step58214⟩, step58215⟩, True.intro⟩, True.intro⟩, step58216⟩, step58217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31621 : Forces 14 118 11 [1,3,0,6,9,0,0,0,8,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step31622 : Forces 14 118 11 [1,3,0,6,9,0,0,0,8,0,10,5,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step17290 : Forces 14 118 10 [1,3,0,6,9,0,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step31616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31617⟩, True.intro⟩, True.intro⟩, step31618⟩, step31619⟩, step31620⟩, True.intro⟩, step31621⟩, step31622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31623 : Forces 14 118 11 [1,3,0,6,0,9,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step31624 : Forces 14 118 11 [1,3,10,6,0,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(676,p 0x6db35492ea92730f1ca40c51862883142),(135,p 0xdae52924d11ce61a2948),(270,p 0x36a94a493447398314a),(676,p 0x32a94a493447398294a),(135,p 0xc94a513447398294a),(135,p 0xc94a5133c7398294a)] ?_
  decide +kernel

theorem step58218 : Forces 14 118 12 [1,3,0,6,10,9,0,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c834518828c2),(2,p 0x36d94a4954c839839ca24418820c2),(2,p 0x6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step58219 : Forces 14 118 12 [1,3,11,6,10,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step99776 : Forces 14 118 13 [1,3,0,6,10,9,11,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step99777 : Forces 14 118 13 [1,3,12,6,10,9,11,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step99778 : Forces 14 118 13 [1,3,0,6,10,9,11,12,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step99779 : Forces 14 118 13 [1,3,0,6,10,9,11,0,8,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step99780 : Forces 14 118 13 [1,3,0,6,10,9,11,0,8,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step58220 : Forces 14 118 12 [1,3,0,6,10,9,11,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step99776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99778⟩, True.intro⟩, step99779⟩, step99780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58221 : Forces 14 118 12 [1,3,0,6,10,9,0,11,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step58222 : Forces 14 118 12 [1,3,0,6,10,9,0,0,8,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step58223 : Forces 14 118 12 [1,3,0,6,10,9,0,0,8,0,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31625 : Forces 14 118 11 [1,3,0,6,10,9,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step58218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58220⟩, step58221⟩, True.intro⟩, step58222⟩, step58223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58224 : Forces 14 118 12 [1,3,0,6,0,9,10,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step58225 : Forces 14 118 12 [1,3,11,6,0,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xdaa529225081a2948),(1,p 0x2ea94a489420294a)] ?_
  decide +kernel

theorem step99781 : Forces 14 118 13 [1,3,0,6,11,9,10,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step99782 : Forces 14 118 13 [1,3,12,6,11,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step99783 : Forces 14 118 13 [1,3,0,6,11,9,10,12,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step99784 : Forces 14 118 13 [1,3,0,6,11,9,10,0,8,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step99785 : Forces 14 118 13 [1,3,0,6,11,9,10,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58226 : Forces 14 118 12 [1,3,0,6,11,9,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step99781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99783⟩, True.intro⟩, step99784⟩, step99785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58227 : Forces 14 118 12 [1,3,0,6,0,9,10,11,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step58228 : Forces 14 118 12 [1,3,0,6,0,9,10,0,8,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step99786 : Forces 14 118 13 [1,3,0,6,0,9,10,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step99787 : Forces 14 118 13 [1,3,12,6,0,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step99788 : Forces 14 118 13 [1,3,0,6,12,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step140644 : Forces 14 118 14 [1,3,0,6,0,9,10,12,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140645 : Forces 14 118 14 [1,3,13,6,0,9,10,12,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140646 : Forces 14 118 14 [1,3,0,6,13,9,10,12,8,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step140647 : Forces 14 118 14 [1,3,0,6,0,9,10,12,8,13,11,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step99789 : Forces 14 118 13 [1,3,0,6,0,9,10,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step140644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140645⟩, True.intro⟩, step140646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99790 : Forces 14 118 13 [1,3,0,6,0,9,10,0,8,12,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step58229 : Forces 14 118 12 [1,3,0,6,0,9,10,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step99786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99787⟩, True.intro⟩, step99788⟩, True.intro⟩, True.intro⟩, step99789⟩, True.intro⟩, step99790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31626 : Forces 14 118 11 [1,3,0,6,0,9,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step58224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58225⟩, True.intro⟩, step58226⟩, True.intro⟩, True.intro⟩, step58227⟩, True.intro⟩, step58228⟩, step58229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58230 : Forces 14 118 12 [1,3,0,6,0,9,0,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step58231 : Forces 14 118 12 [1,3,11,6,0,9,0,10,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step99791 : Forces 14 118 13 [1,3,0,6,11,9,0,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step99792 : Forces 14 118 13 [1,3,12,6,11,9,0,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step140648 : Forces 14 118 14 [1,3,0,6,11,9,12,10,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step140649 : Forces 14 118 14 [1,3,13,6,11,9,12,10,8,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step140650 : Forces 14 118 14 [1,3,0,6,11,9,12,10,8,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step140651 : Forces 14 118 14 [1,3,0,6,11,9,12,10,8,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step99793 : Forces 14 118 13 [1,3,0,6,11,9,12,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step140648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140650⟩, step140651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99794 : Forces 14 118 13 [1,3,0,6,11,9,0,10,8,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step99795 : Forces 14 118 13 [1,3,0,6,11,9,0,10,8,0,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step58232 : Forces 14 118 12 [1,3,0,6,11,9,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step99791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99793⟩, True.intro⟩, True.intro⟩, step99794⟩, step99795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99796 : Forces 14 118 13 [1,3,0,6,0,9,11,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step99797 : Forces 14 118 13 [1,3,12,6,0,9,11,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step99798 : Forces 14 118 13 [1,3,0,6,12,9,11,10,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step99799 : Forces 14 118 13 [1,3,0,6,0,9,11,10,8,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step140652 : Forces 14 118 14 [1,3,0,6,0,9,11,10,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140653 : Forces 14 118 14 [1,3,13,6,0,9,11,10,8,0,12,5,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step140654 : Forces 14 118 14 [1,3,0,6,13,9,11,10,8,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step140655 : Forces 14 118 14 [1,3,0,6,0,9,11,10,8,13,12,5,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step99800 : Forces 14 118 13 [1,3,0,6,0,9,11,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step140652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140653⟩, True.intro⟩, step140654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58233 : Forces 14 118 12 [1,3,0,6,0,9,11,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step99796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99797⟩, True.intro⟩, step99798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99799⟩, step99800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99801 : Forces 14 118 13 [1,3,0,6,0,9,0,10,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step99802 : Forces 14 118 13 [1,3,12,6,0,9,0,10,8,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step99803 : Forces 14 118 13 [1,3,0,6,12,9,0,10,8,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step140656 : Forces 14 118 14 [1,3,0,6,0,9,12,10,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140657 : Forces 14 118 14 [1,3,13,6,0,9,12,10,8,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step140658 : Forces 14 118 14 [1,3,0,6,13,9,12,10,8,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step140659 : Forces 14 118 14 [1,3,0,6,0,9,12,10,8,11,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step99804 : Forces 14 118 13 [1,3,0,6,0,9,12,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step140656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140657⟩, True.intro⟩, step140658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99805 : Forces 14 118 13 [1,3,0,6,0,9,0,10,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step58234 : Forces 14 118 12 [1,3,0,6,0,9,0,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step99801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99802⟩, True.intro⟩, step99803⟩, True.intro⟩, step99804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58235 : Forces 14 118 12 [1,3,0,6,0,9,0,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step31627 : Forces 14 118 11 [1,3,0,6,0,9,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step58230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58231⟩, True.intro⟩, step58232⟩, True.intro⟩, step58233⟩, True.intro⟩, True.intro⟩, step58234⟩, step58235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58236 : Forces 14 118 12 [1,3,0,6,0,9,0,0,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step58237 : Forces 14 118 12 [1,3,11,6,0,9,0,0,8,10,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x6ad64d11ce61a2948)] ?_
  decide +kernel

theorem step58238 : Forces 14 118 12 [1,3,0,6,11,9,0,0,8,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step99806 : Forces 14 118 13 [1,3,0,6,0,9,11,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step99807 : Forces 14 118 13 [1,3,12,6,0,9,11,0,8,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step99808 : Forces 14 118 13 [1,3,0,6,12,9,11,0,8,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step99809 : Forces 14 118 13 [1,3,0,6,0,9,11,12,8,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step99810 : Forces 14 118 13 [1,3,0,6,0,9,11,0,8,10,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step58239 : Forces 14 118 12 [1,3,0,6,0,9,11,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step99806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99807⟩, True.intro⟩, step99808⟩, True.intro⟩, True.intro⟩, step99809⟩, True.intro⟩, True.intro⟩, step99810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99811 : Forces 14 118 13 [1,3,0,6,0,9,0,11,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step99812 : Forces 14 118 13 [1,3,12,6,0,9,0,11,8,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step99813 : Forces 14 118 13 [1,3,0,6,12,9,0,11,8,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step140660 : Forces 14 118 14 [1,3,0,6,0,9,12,11,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140661 : Forces 14 118 14 [1,3,13,6,0,9,12,11,8,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step140662 : Forces 14 118 14 [1,3,0,6,13,9,12,11,8,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step140663 : Forces 14 118 14 [1,3,0,6,0,9,12,11,8,10,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step99814 : Forces 14 118 13 [1,3,0,6,0,9,12,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step140660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140661⟩, True.intro⟩, step140662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99815 : Forces 14 118 13 [1,3,0,6,0,9,0,11,8,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58240 : Forces 14 118 12 [1,3,0,6,0,9,0,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step99811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99812⟩, True.intro⟩, step99813⟩, True.intro⟩, step99814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58241 : Forces 14 118 12 [1,3,0,6,0,9,0,0,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step31628 : Forces 14 118 11 [1,3,0,6,0,9,0,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step58236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58237⟩, True.intro⟩, step58238⟩, True.intro⟩, step58239⟩, step58240⟩, True.intro⟩, True.intro⟩, step58241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58242 : Forces 14 118 12 [1,3,0,6,0,9,0,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step58243 : Forces 14 118 12 [1,3,11,6,0,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step58244 : Forces 14 118 12 [1,3,0,6,11,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step99816 : Forces 14 118 13 [1,3,0,6,0,9,11,0,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step99817 : Forces 14 118 13 [1,3,12,6,0,9,11,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step140664 : Forces 14 118 14 [1,3,0,6,12,9,11,0,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step140665 : Forces 14 118 14 [1,3,13,6,12,9,11,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step140666 : Forces 14 118 14 [1,3,0,6,12,9,11,13,8,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step140667 : Forces 14 118 14 [1,3,0,6,12,9,11,0,8,13,10,5,2] [] Required := by
  refine collision 3 7 8 13 38 ?_
  decide +kernel

theorem step99818 : Forces 14 118 13 [1,3,0,6,12,9,11,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step140664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140666⟩, True.intro⟩, step140667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99819 : Forces 14 118 13 [1,3,0,6,0,9,11,12,8,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step99820 : Forces 14 118 13 [1,3,0,6,0,9,11,0,8,12,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step58245 : Forces 14 118 12 [1,3,0,6,0,9,11,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step99816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99817⟩, True.intro⟩, step99818⟩, True.intro⟩, True.intro⟩, step99819⟩, True.intro⟩, step99820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99821 : Forces 14 118 13 [1,3,0,6,0,9,0,11,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step99822 : Forces 14 118 13 [1,3,12,6,0,9,0,11,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step140668 : Forces 14 118 14 [1,3,0,6,12,9,0,11,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step140669 : Forces 14 118 14 [1,3,13,6,12,9,0,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step165256 : Forces 14 118 15 [1,3,0,6,12,9,13,11,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step165257 : Forces 14 118 15 [1,3,14,6,12,9,13,11,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step165258 : Forces 14 118 15 [1,3,0,6,12,9,13,11,8,14,10,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step140670 : Forces 14 118 14 [1,3,0,6,12,9,13,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step165256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140671 : Forces 14 118 14 [1,3,0,6,12,9,0,11,8,13,10,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step99823 : Forces 14 118 13 [1,3,0,6,12,9,0,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step140668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140670⟩, True.intro⟩, True.intro⟩, step140671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140672 : Forces 14 118 14 [1,3,0,6,0,9,12,11,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140673 : Forces 14 118 14 [1,3,13,6,0,9,12,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step140674 : Forces 14 118 14 [1,3,0,6,13,9,12,11,8,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step140675 : Forces 14 118 14 [1,3,0,6,0,9,12,11,8,13,10,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step99824 : Forces 14 118 13 [1,3,0,6,0,9,12,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step140672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140673⟩, True.intro⟩, step140674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99825 : Forces 14 118 13 [1,3,0,6,0,9,0,11,8,12,10,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step58246 : Forces 14 118 12 [1,3,0,6,0,9,0,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step99821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99822⟩, True.intro⟩, step99823⟩, True.intro⟩, step99824⟩, True.intro⟩, True.intro⟩, step99825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58247 : Forces 14 118 12 [1,3,0,6,0,9,0,0,8,11,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step31629 : Forces 14 118 11 [1,3,0,6,0,9,0,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step58242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58243⟩, True.intro⟩, step58244⟩, True.intro⟩, step58245⟩, step58246⟩, True.intro⟩, step58247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17291 : Forces 14 118 10 [1,3,0,6,0,9,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step31623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31624⟩, True.intro⟩, step31625⟩, True.intro⟩, step31626⟩, step31627⟩, True.intro⟩, step31628⟩, step31629⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
