import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step94343 : Forces 13 101 10 [3,1,0,5,7,0,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step94344 : Forces 13 101 10 [3,1,9,5,7,0,0,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step94345 : Forces 13 101 10 [3,1,0,5,7,9,0,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32caa990730739439c82c518828c2),(2,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step94346 : Forces 13 101 10 [3,1,0,5,7,0,9,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32caa4a0e44731439882c518828c2),(2,p 0x154c8420318c)] ?_
  decide +kernel

theorem step158534 : Forces 13 101 11 [3,1,0,5,7,0,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step158535 : Forces 13 101 11 [3,1,10,5,7,0,0,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step158536 : Forces 13 101 11 [3,1,0,5,7,10,0,9,0,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce)] ?_
  decide +kernel

theorem step242044 : Forces 13 101 12 [3,1,0,5,7,0,10,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step242045 : Forces 13 101 12 [3,1,11,5,7,0,10,9,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step242046 : Forces 13 101 12 [3,1,0,5,7,11,10,9,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x1964a4a04a4e2c518828c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step397699 : Forces 13 101 14 [3,1,0,5,7,0,10,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step397700 : Forces 13 101 14 [3,1,13,5,7,0,10,9,11,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step397701 : Forces 13 101 14 [3,1,0,5,7,13,10,9,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step397702 : Forces 13 101 14 [3,1,0,5,7,0,10,9,11,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step337593 : Forces 13 101 13 [3,1,0,5,7,0,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step397699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397700⟩, True.intro⟩, True.intro⟩, step397701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242047 : Forces 13 101 12 [3,1,0,5,7,0,10,9,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step337593
  decide +kernel

theorem step242048 : Forces 13 101 12 [3,1,0,5,7,0,10,9,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step158537 : Forces 13 101 11 [3,1,0,5,7,0,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step242044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242045⟩, True.intro⟩, True.intro⟩, step242046⟩, True.intro⟩, True.intro⟩, step242047⟩, step242048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242049 : Forces 13 101 12 [3,1,0,5,7,0,0,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step242050 : Forces 13 101 12 [3,1,11,5,7,0,0,9,10,0,6,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step242051 : Forces 13 101 12 [3,1,0,5,7,11,0,9,10,0,6,2] [] Required := by
  refine priced 9997 [(476,p 0xc98a48c520a92730839441c834618830c2),(476,p 0xc98a48c520990730839439c82c518828c2),(953,p 0xa52839ce)] ?_
  decide +kernel

theorem step397703 : Forces 13 101 14 [3,1,0,5,7,0,11,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step397704 : Forces 13 101 14 [3,1,13,5,7,0,11,9,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step397705 : Forces 13 101 14 [3,1,0,5,7,13,11,9,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step397706 : Forces 13 101 14 [3,1,0,5,7,0,11,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step337594 : Forces 13 101 13 [3,1,0,5,7,0,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step397703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397704⟩, True.intro⟩, True.intro⟩, step397705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242052 : Forces 13 101 12 [3,1,0,5,7,0,11,9,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step337594
  decide +kernel

theorem step242053 : Forces 13 101 12 [3,1,0,5,7,0,0,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step158538 : Forces 13 101 11 [3,1,0,5,7,0,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step242049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242050⟩, True.intro⟩, True.intro⟩, step242051⟩, step242052⟩, True.intro⟩, True.intro⟩, step242053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242054 : Forces 13 101 12 [3,1,0,5,7,0,0,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step242055 : Forces 13 101 12 [3,1,11,5,7,0,0,9,0,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step242056 : Forces 13 101 12 [3,1,0,5,7,11,0,9,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step397707 : Forces 13 101 14 [3,1,0,5,7,0,11,9,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step397708 : Forces 13 101 14 [3,1,13,5,7,0,11,9,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step397709 : Forces 13 101 14 [3,1,0,5,7,13,11,9,0,10,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step397710 : Forces 13 101 14 [3,1,0,5,7,0,11,9,13,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step337595 : Forces 13 101 13 [3,1,0,5,7,0,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step397707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397708⟩, True.intro⟩, True.intro⟩, step397709⟩, True.intro⟩, True.intro⟩, step397710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242057 : Forces 13 101 12 [3,1,0,5,7,0,11,9,0,10,6,2] [] Required := by
  refine advance 3 5 ?_ step337595
  decide +kernel

theorem step242058 : Forces 13 101 12 [3,1,0,5,7,0,0,9,11,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step158539 : Forces 13 101 11 [3,1,0,5,7,0,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step242054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242055⟩, True.intro⟩, True.intro⟩, step242056⟩, step242057⟩, True.intro⟩, step242058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94347 : Forces 13 101 10 [3,1,0,5,7,0,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step158534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158535⟩, True.intro⟩, True.intro⟩, step158536⟩, step158537⟩, True.intro⟩, step158538⟩, step158539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94348 : Forces 13 101 10 [3,1,0,5,7,0,0,0,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32629255344731439882c518828c2),(2,p 0xa52889e318c)] ?_
  decide +kernel

theorem step94349 : Forces 13 101 10 [3,1,0,5,7,0,0,0,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x1955344731439882c518828c2),(2,p 0x2689e318c)] ?_
  decide +kernel

theorem step46005 : Forces 13 101 9 [3,1,0,5,7,0,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step94343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94344⟩, True.intro⟩, True.intro⟩, step94345⟩, step94346⟩, step94347⟩, step94348⟩, step94349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20237 : Forces 13 101 8 [3,1,0,5,7,0,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46005
  decide +kernel

theorem step94350 : Forces 13 101 10 [3,1,0,5,0,7,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94351 : Forces 13 101 10 [3,1,9,5,0,7,0,0,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step158540 : Forces 13 101 11 [3,1,0,5,9,7,0,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step158541 : Forces 13 101 11 [3,1,10,5,9,7,0,0,0,0,6,2] [] Required := by
  refine collision 1 4 4 6 16 ?_
  decide +kernel

theorem step242059 : Forces 13 101 12 [3,1,0,5,9,7,10,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step242060 : Forces 13 101 12 [3,1,11,5,9,7,10,0,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step242061 : Forces 13 101 12 [3,1,0,5,9,7,10,11,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step337596 : Forces 13 101 13 [3,1,0,5,9,7,10,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337597 : Forces 13 101 13 [3,1,12,5,9,7,10,0,11,0,6,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step397711 : Forces 13 101 14 [3,1,0,5,9,7,10,12,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397712 : Forces 13 101 14 [3,1,13,5,9,7,10,12,11,0,6,2] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step397713 : Forces 13 101 14 [3,1,0,5,9,7,10,12,11,13,6,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step337598 : Forces 13 101 13 [3,1,0,5,9,7,10,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step397711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337599 : Forces 13 101 13 [3,1,0,5,9,7,10,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step242062 : Forces 13 101 12 [3,1,0,5,9,7,10,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step337596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337598⟩, True.intro⟩, step337599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242063 : Forces 13 101 12 [3,1,0,5,9,7,10,0,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step158542 : Forces 13 101 11 [3,1,0,5,9,7,10,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step242059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242061⟩, step242062⟩, step242063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242064 : Forces 13 101 12 [3,1,0,5,9,7,0,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step242065 : Forces 13 101 12 [3,1,11,5,9,7,0,10,0,0,6,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step242066 : Forces 13 101 12 [3,1,0,5,9,7,11,10,0,0,6,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step242067 : Forces 13 101 12 [3,1,0,5,9,7,0,10,11,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step337600 : Forces 13 101 13 [3,1,0,5,9,7,0,10,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step337601 : Forces 13 101 13 [3,1,12,5,9,7,0,10,0,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step337602 : Forces 13 101 13 [3,1,0,5,9,7,12,10,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step397714 : Forces 13 101 14 [3,1,0,5,9,7,0,10,12,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step397715 : Forces 13 101 14 [3,1,13,5,9,7,0,10,12,11,6,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step397716 : Forces 13 101 14 [3,1,0,5,9,7,13,10,12,11,6,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step337603 : Forces 13 101 13 [3,1,0,5,9,7,0,10,12,11,6,2] [] Required := by
  refine splitGap ?_ step397714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242068 : Forces 13 101 12 [3,1,0,5,9,7,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step337600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337602⟩, True.intro⟩, step337603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158543 : Forces 13 101 11 [3,1,0,5,9,7,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step242064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242066⟩, True.intro⟩, step242067⟩, step242068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242069 : Forces 13 101 12 [3,1,0,5,9,7,0,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step242070 : Forces 13 101 12 [3,1,11,5,9,7,0,0,10,0,6,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step337604 : Forces 13 101 13 [3,1,0,5,9,7,11,0,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337605 : Forces 13 101 13 [3,1,12,5,9,7,11,0,10,0,6,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step397717 : Forces 13 101 14 [3,1,0,5,9,7,11,12,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397718 : Forces 13 101 14 [3,1,13,5,9,7,11,12,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step397719 : Forces 13 101 14 [3,1,0,5,9,7,11,12,10,13,6,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step337606 : Forces 13 101 13 [3,1,0,5,9,7,11,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step397717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337607 : Forces 13 101 13 [3,1,0,5,9,7,11,0,10,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step242071 : Forces 13 101 12 [3,1,0,5,9,7,11,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step337604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337606⟩, True.intro⟩, step337607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242072 : Forces 13 101 12 [3,1,0,5,9,7,0,11,10,0,6,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step242073 : Forces 13 101 12 [3,1,0,5,9,7,0,0,10,11,6,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step158544 : Forces 13 101 11 [3,1,0,5,9,7,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step242069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242071⟩, step242072⟩, True.intro⟩, step242073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158545 : Forces 13 101 11 [3,1,0,5,9,7,0,0,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step94352 : Forces 13 101 10 [3,1,0,5,9,7,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step158540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158542⟩, step158543⟩, step158544⟩, step158545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158546 : Forces 13 101 11 [3,1,0,5,0,7,9,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step158547 : Forces 13 101 11 [3,1,10,5,0,7,9,0,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 16 ?_
  decide +kernel

theorem step242074 : Forces 13 101 12 [3,1,0,5,10,7,9,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step242075 : Forces 13 101 12 [3,1,11,5,10,7,9,0,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step337608 : Forces 13 101 13 [3,1,0,5,10,7,9,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step337609 : Forces 13 101 13 [3,1,12,5,10,7,9,11,0,0,6,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step397720 : Forces 13 101 14 [3,1,0,5,10,7,9,11,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397721 : Forces 13 101 14 [3,1,13,5,10,7,9,11,12,0,6,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step397722 : Forces 13 101 14 [3,1,0,5,10,7,9,11,12,13,6,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step337610 : Forces 13 101 13 [3,1,0,5,10,7,9,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step397720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337611 : Forces 13 101 13 [3,1,0,5,10,7,9,11,0,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step242076 : Forces 13 101 12 [3,1,0,5,10,7,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step337608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337610⟩, step337611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337612 : Forces 13 101 13 [3,1,0,5,10,7,9,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337613 : Forces 13 101 13 [3,1,12,5,10,7,9,0,11,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step397723 : Forces 13 101 14 [3,1,0,5,10,7,9,12,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397724 : Forces 13 101 14 [3,1,13,5,10,7,9,12,11,0,6,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step397725 : Forces 13 101 14 [3,1,0,5,10,7,9,12,11,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step337614 : Forces 13 101 13 [3,1,0,5,10,7,9,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step397723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337615 : Forces 13 101 13 [3,1,0,5,10,7,9,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step242077 : Forces 13 101 12 [3,1,0,5,10,7,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step337612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337614⟩, True.intro⟩, step337615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242078 : Forces 13 101 12 [3,1,0,5,10,7,9,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step158548 : Forces 13 101 11 [3,1,0,5,10,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step242074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242076⟩, step242077⟩, step242078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242079 : Forces 13 101 12 [3,1,0,5,0,7,9,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step242080 : Forces 13 101 12 [3,1,11,5,0,7,9,10,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step242081 : Forces 13 101 12 [3,1,0,5,11,7,9,10,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step337616 : Forces 13 101 13 [3,1,0,5,0,7,9,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337617 : Forces 13 101 13 [3,1,12,5,0,7,9,10,11,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step337618 : Forces 13 101 13 [3,1,0,5,12,7,9,10,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step397726 : Forces 13 101 14 [3,1,0,5,0,7,9,10,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step397727 : Forces 13 101 14 [3,1,13,5,0,7,9,10,11,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step397728 : Forces 13 101 14 [3,1,0,5,13,7,9,10,11,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step337619 : Forces 13 101 13 [3,1,0,5,0,7,9,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step397726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397727⟩, True.intro⟩, step397728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242082 : Forces 13 101 12 [3,1,0,5,0,7,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step337616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337617⟩, True.intro⟩, step337618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242083 : Forces 13 101 12 [3,1,0,5,0,7,9,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step158549 : Forces 13 101 11 [3,1,0,5,0,7,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step242079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242080⟩, True.intro⟩, step242081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242082⟩, step242083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242084 : Forces 13 101 12 [3,1,0,5,0,7,9,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step242085 : Forces 13 101 12 [3,1,11,5,0,7,9,0,10,0,6,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step242086 : Forces 13 101 12 [3,1,0,5,11,7,9,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step337620 : Forces 13 101 13 [3,1,0,5,0,7,9,11,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337621 : Forces 13 101 13 [3,1,12,5,0,7,9,11,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step397729 : Forces 13 101 14 [3,1,0,5,12,7,9,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397730 : Forces 13 101 14 [3,1,13,5,12,7,9,11,10,0,6,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step397731 : Forces 13 101 14 [3,1,0,5,12,7,9,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step337622 : Forces 13 101 13 [3,1,0,5,12,7,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step397729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337623 : Forces 13 101 13 [3,1,0,5,0,7,9,11,10,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step242087 : Forces 13 101 12 [3,1,0,5,0,7,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step337620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337621⟩, True.intro⟩, step337622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337624 : Forces 13 101 13 [3,1,0,5,0,7,9,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step337625 : Forces 13 101 13 [3,1,12,5,0,7,9,0,10,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step337626 : Forces 13 101 13 [3,1,0,5,12,7,9,0,10,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step337627 : Forces 13 101 13 [3,1,0,5,0,7,9,12,10,11,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step242088 : Forces 13 101 12 [3,1,0,5,0,7,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step337624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337625⟩, True.intro⟩, step337626⟩, True.intro⟩, True.intro⟩, step337627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158550 : Forces 13 101 11 [3,1,0,5,0,7,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step242084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242085⟩, True.intro⟩, step242086⟩, True.intro⟩, True.intro⟩, step242087⟩, True.intro⟩, step242088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158551 : Forces 13 101 11 [3,1,0,5,0,7,9,0,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step94353 : Forces 13 101 10 [3,1,0,5,0,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step158546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158547⟩, True.intro⟩, step158548⟩, True.intro⟩, True.intro⟩, step158549⟩, step158550⟩, step158551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158552 : Forces 13 101 11 [3,1,0,5,0,7,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158553 : Forces 13 101 11 [3,1,10,5,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step242089 : Forces 13 101 12 [3,1,0,5,10,7,0,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step242090 : Forces 13 101 12 [3,1,11,5,10,7,0,9,0,0,6,2] [] Required := by
  refine collision 1 4 4 6 17 ?_
  decide +kernel

theorem step337628 : Forces 13 101 13 [3,1,0,5,10,7,11,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step337629 : Forces 13 101 13 [3,1,12,5,10,7,11,9,0,0,6,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step397732 : Forces 13 101 14 [3,1,0,5,10,7,11,9,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397733 : Forces 13 101 14 [3,1,13,5,10,7,11,9,12,0,6,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step397734 : Forces 13 101 14 [3,1,0,5,10,7,11,9,12,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step337630 : Forces 13 101 13 [3,1,0,5,10,7,11,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step397732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337631 : Forces 13 101 13 [3,1,0,5,10,7,11,9,0,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step242091 : Forces 13 101 12 [3,1,0,5,10,7,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step337628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337630⟩, step337631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337632 : Forces 13 101 13 [3,1,0,5,10,7,0,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step337633 : Forces 13 101 13 [3,1,12,5,10,7,0,9,11,0,6,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step397735 : Forces 13 101 14 [3,1,0,5,10,7,12,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397736 : Forces 13 101 14 [3,1,13,5,10,7,12,9,11,0,6,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step397737 : Forces 13 101 14 [3,1,0,5,10,7,12,9,11,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step337634 : Forces 13 101 13 [3,1,0,5,10,7,12,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step397735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337635 : Forces 13 101 13 [3,1,0,5,10,7,0,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step242092 : Forces 13 101 12 [3,1,0,5,10,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step337632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337634⟩, True.intro⟩, True.intro⟩, step337635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242093 : Forces 13 101 12 [3,1,0,5,10,7,0,9,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step158554 : Forces 13 101 11 [3,1,0,5,10,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step242089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242091⟩, True.intro⟩, step242092⟩, step242093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242094 : Forces 13 101 12 [3,1,0,5,0,7,10,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step242095 : Forces 13 101 12 [3,1,11,5,0,7,10,9,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step337636 : Forces 13 101 13 [3,1,0,5,11,7,10,9,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step337637 : Forces 13 101 13 [3,1,12,5,11,7,10,9,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step397738 : Forces 13 101 14 [3,1,0,5,11,7,10,9,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397739 : Forces 13 101 14 [3,1,13,5,11,7,10,9,12,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step397740 : Forces 13 101 14 [3,1,0,5,11,7,10,9,12,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step337638 : Forces 13 101 13 [3,1,0,5,11,7,10,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step397738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337639 : Forces 13 101 13 [3,1,0,5,11,7,10,9,0,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step242096 : Forces 13 101 12 [3,1,0,5,11,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step337636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337638⟩, step337639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337640 : Forces 13 101 13 [3,1,0,5,0,7,10,9,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337641 : Forces 13 101 13 [3,1,12,5,0,7,10,9,11,0,6,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step337642 : Forces 13 101 13 [3,1,0,5,12,7,10,9,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step337643 : Forces 13 101 13 [3,1,0,5,0,7,10,9,11,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step242097 : Forces 13 101 12 [3,1,0,5,0,7,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step337640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337641⟩, True.intro⟩, step337642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242098 : Forces 13 101 12 [3,1,0,5,0,7,10,9,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step158555 : Forces 13 101 11 [3,1,0,5,0,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step242094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242095⟩, True.intro⟩, step242096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242097⟩, step242098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242099 : Forces 13 101 12 [3,1,0,5,0,7,0,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step242100 : Forces 13 101 12 [3,1,11,5,0,7,0,9,10,0,6,2] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step337644 : Forces 13 101 13 [3,1,0,5,11,7,0,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step337645 : Forces 13 101 13 [3,1,12,5,11,7,0,9,10,0,6,2] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step337646 : Forces 13 101 13 [3,1,0,5,11,7,12,9,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step337647 : Forces 13 101 13 [3,1,0,5,11,7,0,9,10,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step242101 : Forces 13 101 12 [3,1,0,5,11,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step337644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337646⟩, True.intro⟩, True.intro⟩, step337647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337648 : Forces 13 101 13 [3,1,0,5,0,7,11,9,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337649 : Forces 13 101 13 [3,1,12,5,0,7,11,9,10,0,6,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step337650 : Forces 13 101 13 [3,1,0,5,12,7,11,9,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step337651 : Forces 13 101 13 [3,1,0,5,0,7,11,9,10,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step242102 : Forces 13 101 12 [3,1,0,5,0,7,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step337648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337649⟩, True.intro⟩, step337650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242103 : Forces 13 101 12 [3,1,0,5,0,7,0,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step158556 : Forces 13 101 11 [3,1,0,5,0,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step242099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242100⟩, True.intro⟩, step242101⟩, True.intro⟩, step242102⟩, True.intro⟩, True.intro⟩, step242103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242104 : Forces 13 101 12 [3,1,0,5,0,7,0,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step242105 : Forces 13 101 12 [3,1,11,5,0,7,0,9,0,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step242106 : Forces 13 101 12 [3,1,0,5,11,7,0,9,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step242107 : Forces 13 101 12 [3,1,0,5,0,7,11,9,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step337652 : Forces 13 101 13 [3,1,0,5,0,7,0,9,11,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step337653 : Forces 13 101 13 [3,1,12,5,0,7,0,9,11,10,6,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step397741 : Forces 13 101 14 [3,1,0,5,12,7,0,9,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step397742 : Forces 13 101 14 [3,1,13,5,12,7,0,9,11,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step397743 : Forces 13 101 14 [3,1,0,5,12,7,13,9,11,10,6,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step337654 : Forces 13 101 13 [3,1,0,5,12,7,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step397741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337655 : Forces 13 101 13 [3,1,0,5,0,7,12,9,11,10,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step242108 : Forces 13 101 12 [3,1,0,5,0,7,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step337652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337653⟩, True.intro⟩, step337654⟩, True.intro⟩, step337655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158557 : Forces 13 101 11 [3,1,0,5,0,7,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step242104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242105⟩, True.intro⟩, step242106⟩, True.intro⟩, step242107⟩, True.intro⟩, step242108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94354 : Forces 13 101 10 [3,1,0,5,0,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step158552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158553⟩, True.intro⟩, step158554⟩, True.intro⟩, step158555⟩, True.intro⟩, step158556⟩, step158557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158558 : Forces 13 101 11 [3,1,0,5,0,7,0,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158559 : Forces 13 101 11 [3,1,10,5,0,7,0,0,9,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step242109 : Forces 13 101 12 [3,1,0,5,10,7,0,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step242110 : Forces 13 101 12 [3,1,11,5,10,7,0,0,9,0,6,2] [] Required := by
  refine collision 1 4 4 6 17 ?_
  decide +kernel

theorem step337656 : Forces 13 101 13 [3,1,0,5,10,7,11,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337657 : Forces 13 101 13 [3,1,12,5,10,7,11,0,9,0,6,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step397744 : Forces 13 101 14 [3,1,0,5,10,7,11,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397745 : Forces 13 101 14 [3,1,13,5,10,7,11,12,9,0,6,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step397746 : Forces 13 101 14 [3,1,0,5,10,7,11,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step337658 : Forces 13 101 13 [3,1,0,5,10,7,11,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step397744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337659 : Forces 13 101 13 [3,1,0,5,10,7,11,0,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step242111 : Forces 13 101 12 [3,1,0,5,10,7,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step337656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337658⟩, True.intro⟩, step337659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337660 : Forces 13 101 13 [3,1,0,5,10,7,0,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step337661 : Forces 13 101 13 [3,1,12,5,10,7,0,11,9,0,6,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step397747 : Forces 13 101 14 [3,1,0,5,10,7,12,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397748 : Forces 13 101 14 [3,1,13,5,10,7,12,11,9,0,6,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step397749 : Forces 13 101 14 [3,1,0,5,10,7,12,11,9,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step337662 : Forces 13 101 13 [3,1,0,5,10,7,12,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step397747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337663 : Forces 13 101 13 [3,1,0,5,10,7,0,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step242112 : Forces 13 101 12 [3,1,0,5,10,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step337660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337662⟩, True.intro⟩, True.intro⟩, step337663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242113 : Forces 13 101 12 [3,1,0,5,10,7,0,0,9,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step158560 : Forces 13 101 11 [3,1,0,5,10,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step242109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242111⟩, step242112⟩, True.intro⟩, step242113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242114 : Forces 13 101 12 [3,1,0,5,0,7,10,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step242115 : Forces 13 101 12 [3,1,11,5,0,7,10,0,9,0,6,2] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step337664 : Forces 13 101 13 [3,1,0,5,11,7,10,0,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337665 : Forces 13 101 13 [3,1,12,5,11,7,10,0,9,0,6,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step397750 : Forces 13 101 14 [3,1,0,5,11,7,10,12,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397751 : Forces 13 101 14 [3,1,13,5,11,7,10,12,9,0,6,2] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step397752 : Forces 13 101 14 [3,1,0,5,11,7,10,12,9,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step337666 : Forces 13 101 13 [3,1,0,5,11,7,10,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step397750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337667 : Forces 13 101 13 [3,1,0,5,11,7,10,0,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step242116 : Forces 13 101 12 [3,1,0,5,11,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step337664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337666⟩, True.intro⟩, step337667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337668 : Forces 13 101 13 [3,1,0,5,0,7,10,11,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337669 : Forces 13 101 13 [3,1,12,5,0,7,10,11,9,0,6,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step337670 : Forces 13 101 13 [3,1,0,5,12,7,10,11,9,0,6,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step337671 : Forces 13 101 13 [3,1,0,5,0,7,10,11,9,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step242117 : Forces 13 101 12 [3,1,0,5,0,7,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step337668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337669⟩, True.intro⟩, step337670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242118 : Forces 13 101 12 [3,1,0,5,0,7,10,0,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step158561 : Forces 13 101 11 [3,1,0,5,0,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step242114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242115⟩, True.intro⟩, step242116⟩, True.intro⟩, True.intro⟩, step242117⟩, True.intro⟩, step242118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242119 : Forces 13 101 12 [3,1,0,5,0,7,0,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step242120 : Forces 13 101 12 [3,1,11,5,0,7,0,10,9,0,6,2] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step337672 : Forces 13 101 13 [3,1,0,5,11,7,0,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step337673 : Forces 13 101 13 [3,1,12,5,11,7,0,10,9,0,6,2] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step337674 : Forces 13 101 13 [3,1,0,5,11,7,12,10,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step337675 : Forces 13 101 13 [3,1,0,5,11,7,0,10,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step242121 : Forces 13 101 12 [3,1,0,5,11,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step337672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337674⟩, True.intro⟩, True.intro⟩, step337675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337676 : Forces 13 101 13 [3,1,0,5,0,7,11,10,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337677 : Forces 13 101 13 [3,1,12,5,0,7,11,10,9,0,6,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step337678 : Forces 13 101 13 [3,1,0,5,12,7,11,10,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step337679 : Forces 13 101 13 [3,1,0,5,0,7,11,10,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step242122 : Forces 13 101 12 [3,1,0,5,0,7,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step337676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337677⟩, True.intro⟩, step337678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242123 : Forces 13 101 12 [3,1,0,5,0,7,0,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step158562 : Forces 13 101 11 [3,1,0,5,0,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step242119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242120⟩, True.intro⟩, step242121⟩, True.intro⟩, step242122⟩, True.intro⟩, True.intro⟩, step242123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242124 : Forces 13 101 12 [3,1,0,5,0,7,0,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step242125 : Forces 13 101 12 [3,1,11,5,0,7,0,0,9,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step242126 : Forces 13 101 12 [3,1,0,5,11,7,0,0,9,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step242127 : Forces 13 101 12 [3,1,0,5,0,7,11,0,9,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step337680 : Forces 13 101 13 [3,1,0,5,0,7,0,11,9,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step337681 : Forces 13 101 13 [3,1,12,5,0,7,0,11,9,10,6,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step337682 : Forces 13 101 13 [3,1,0,5,12,7,0,11,9,10,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step337683 : Forces 13 101 13 [3,1,0,5,0,7,12,11,9,10,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step242128 : Forces 13 101 12 [3,1,0,5,0,7,0,11,9,10,6,2] [] Required := by
  refine splitGap ?_ step337680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337681⟩, True.intro⟩, step337682⟩, True.intro⟩, step337683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158563 : Forces 13 101 11 [3,1,0,5,0,7,0,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step242124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242125⟩, True.intro⟩, step242126⟩, True.intro⟩, step242127⟩, step242128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94355 : Forces 13 101 10 [3,1,0,5,0,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step158558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158559⟩, True.intro⟩, step158560⟩, True.intro⟩, step158561⟩, step158562⟩, True.intro⟩, step158563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158564 : Forces 13 101 11 [3,1,0,5,0,7,0,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158565 : Forces 13 101 11 [3,1,10,5,0,7,0,0,0,9,6,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step158566 : Forces 13 101 11 [3,1,0,5,10,7,0,0,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step158567 : Forces 13 101 11 [3,1,0,5,0,7,10,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step242129 : Forces 13 101 12 [3,1,0,5,0,7,0,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step242130 : Forces 13 101 12 [3,1,11,5,0,7,0,10,0,9,6,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step337684 : Forces 13 101 13 [3,1,0,5,11,7,0,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step337685 : Forces 13 101 13 [3,1,12,5,11,7,0,10,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step397753 : Forces 13 101 14 [3,1,0,5,11,7,12,10,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397754 : Forces 13 101 14 [3,1,13,5,11,7,12,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step397755 : Forces 13 101 14 [3,1,0,5,11,7,12,10,13,9,6,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step337686 : Forces 13 101 13 [3,1,0,5,11,7,12,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step397753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397756 : Forces 13 101 14 [3,1,0,5,11,7,0,10,12,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step397757 : Forces 13 101 14 [3,1,13,5,11,7,0,10,12,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step397758 : Forces 13 101 14 [3,1,0,5,11,7,13,10,12,9,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step337687 : Forces 13 101 13 [3,1,0,5,11,7,0,10,12,9,6,2] [] Required := by
  refine splitGap ?_ step397756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242131 : Forces 13 101 12 [3,1,0,5,11,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step337684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337686⟩, True.intro⟩, step337687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337688 : Forces 13 101 13 [3,1,0,5,0,7,11,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337689 : Forces 13 101 13 [3,1,12,5,0,7,11,10,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step337690 : Forces 13 101 13 [3,1,0,5,12,7,11,10,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step337691 : Forces 13 101 13 [3,1,0,5,0,7,11,10,12,9,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step242132 : Forces 13 101 12 [3,1,0,5,0,7,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step337688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337689⟩, True.intro⟩, step337690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337692 : Forces 13 101 13 [3,1,0,5,0,7,0,10,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step337693 : Forces 13 101 13 [3,1,12,5,0,7,0,10,11,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step337694 : Forces 13 101 13 [3,1,0,5,12,7,0,10,11,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step397759 : Forces 13 101 14 [3,1,0,5,0,7,12,10,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step397760 : Forces 13 101 14 [3,1,13,5,0,7,12,10,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step397761 : Forces 13 101 14 [3,1,0,5,13,7,12,10,11,9,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step337695 : Forces 13 101 13 [3,1,0,5,0,7,12,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step397759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397760⟩, True.intro⟩, step397761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242133 : Forces 13 101 12 [3,1,0,5,0,7,0,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step337692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337693⟩, True.intro⟩, step337694⟩, True.intro⟩, step337695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158568 : Forces 13 101 11 [3,1,0,5,0,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step242129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242130⟩, True.intro⟩, step242131⟩, True.intro⟩, step242132⟩, True.intro⟩, step242133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242134 : Forces 13 101 12 [3,1,0,5,0,7,0,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step242135 : Forces 13 101 12 [3,1,11,5,0,7,0,0,10,9,6,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step337696 : Forces 13 101 13 [3,1,0,5,11,7,0,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step337697 : Forces 13 101 13 [3,1,12,5,11,7,0,0,10,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step337698 : Forces 13 101 13 [3,1,0,5,11,7,12,0,10,9,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step397762 : Forces 13 101 14 [3,1,0,5,11,7,0,12,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step397763 : Forces 13 101 14 [3,1,13,5,11,7,0,12,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step397764 : Forces 13 101 14 [3,1,0,5,11,7,13,12,10,9,6,2] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step337699 : Forces 13 101 13 [3,1,0,5,11,7,0,12,10,9,6,2] [] Required := by
  refine splitGap ?_ step397762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242136 : Forces 13 101 12 [3,1,0,5,11,7,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step337696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337698⟩, step337699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337700 : Forces 13 101 13 [3,1,0,5,0,7,11,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step337701 : Forces 13 101 13 [3,1,12,5,0,7,11,0,10,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step337702 : Forces 13 101 13 [3,1,0,5,12,7,11,0,10,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step397765 : Forces 13 101 14 [3,1,0,5,0,7,11,12,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step397766 : Forces 13 101 14 [3,1,13,5,0,7,11,12,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step397767 : Forces 13 101 14 [3,1,0,5,13,7,11,12,10,9,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step337703 : Forces 13 101 13 [3,1,0,5,0,7,11,12,10,9,6,2] [] Required := by
  refine splitGap ?_ step397765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397766⟩, True.intro⟩, step397767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242137 : Forces 13 101 12 [3,1,0,5,0,7,11,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step337700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337701⟩, True.intro⟩, step337702⟩, True.intro⟩, True.intro⟩, step337703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337704 : Forces 13 101 13 [3,1,0,5,0,7,0,11,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step337705 : Forces 13 101 13 [3,1,12,5,0,7,0,11,10,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step337706 : Forces 13 101 13 [3,1,0,5,12,7,0,11,10,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step337707 : Forces 13 101 13 [3,1,0,5,0,7,12,11,10,9,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step242138 : Forces 13 101 12 [3,1,0,5,0,7,0,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step337704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337705⟩, True.intro⟩, step337706⟩, True.intro⟩, step337707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158569 : Forces 13 101 11 [3,1,0,5,0,7,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step242134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242135⟩, True.intro⟩, step242136⟩, True.intro⟩, step242137⟩, step242138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94356 : Forces 13 101 10 [3,1,0,5,0,7,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step158564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158565⟩, True.intro⟩, step158566⟩, True.intro⟩, step158567⟩, step158568⟩, step158569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46006 : Forces 13 101 9 [3,1,0,5,0,7,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step94350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94351⟩, True.intro⟩, step94352⟩, True.intro⟩, step94353⟩, step94354⟩, step94355⟩, step94356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20238 : Forces 13 101 8 [3,1,0,5,0,7,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46006
  decide +kernel

end Pure13L101
