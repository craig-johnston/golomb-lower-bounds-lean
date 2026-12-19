import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45536 : Forces 13 101 9 [2,1,0,0,0,7,0,6,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45537 : Forces 13 101 9 [2,1,8,0,0,7,0,6,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157195 : Forces 13 101 11 [2,1,0,8,0,7,0,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157196 : Forces 13 101 11 [2,1,10,8,0,7,0,6,0,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step239691 : Forces 13 101 12 [2,1,0,8,10,7,0,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step239692 : Forces 13 101 12 [2,1,11,8,10,7,0,6,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step239693 : Forces 13 101 12 [2,1,0,8,10,7,11,6,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step239694 : Forces 13 101 12 [2,1,0,8,10,7,0,6,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step335124 : Forces 13 101 13 [2,1,0,8,10,7,0,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step335125 : Forces 13 101 13 [2,1,12,8,10,7,0,6,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step335126 : Forces 13 101 13 [2,1,0,8,10,7,12,6,0,11,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step335127 : Forces 13 101 13 [2,1,0,8,10,7,0,6,12,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step239695 : Forces 13 101 12 [2,1,0,8,10,7,0,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step335124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335126⟩, True.intro⟩, step335127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157197 : Forces 13 101 11 [2,1,0,8,10,7,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239693⟩, True.intro⟩, step239694⟩, step239695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239696 : Forces 13 101 12 [2,1,0,8,0,7,10,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step239697 : Forces 13 101 12 [2,1,11,8,0,7,10,6,0,0,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(3334,p 0x94a4294a)] ?_
  decide +kernel

theorem step335128 : Forces 13 101 13 [2,1,0,8,11,7,10,6,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step335129 : Forces 13 101 13 [2,1,12,8,11,7,10,6,0,0,5,4] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step335130 : Forces 13 101 13 [2,1,0,8,11,7,10,6,12,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step335131 : Forces 13 101 13 [2,1,0,8,11,7,10,6,0,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step239698 : Forces 13 101 12 [2,1,0,8,11,7,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step335128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335130⟩, step335131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239699 : Forces 13 101 12 [2,1,0,8,0,7,10,6,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step239700 : Forces 13 101 12 [2,1,0,8,0,7,10,6,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157198 : Forces 13 101 11 [2,1,0,8,0,7,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239697⟩, True.intro⟩, step239698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239699⟩, step239700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239701 : Forces 13 101 12 [2,1,0,8,0,7,0,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step239702 : Forces 13 101 12 [2,1,11,8,0,7,0,6,10,0,5,4] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step335132 : Forces 13 101 13 [2,1,0,8,11,7,0,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step335133 : Forces 13 101 13 [2,1,12,8,11,7,0,6,10,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step335134 : Forces 13 101 13 [2,1,0,8,11,7,12,6,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step396846 : Forces 13 101 14 [2,1,0,8,11,7,0,6,10,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step396847 : Forces 13 101 14 [2,1,13,8,11,7,0,6,10,12,5,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step396848 : Forces 13 101 14 [2,1,0,8,11,7,13,6,10,12,5,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step335135 : Forces 13 101 13 [2,1,0,8,11,7,0,6,10,12,5,4] [] Required := by
  refine splitGap ?_ step396846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239703 : Forces 13 101 12 [2,1,0,8,11,7,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step335132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335134⟩, True.intro⟩, True.intro⟩, step335135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335136 : Forces 13 101 13 [2,1,0,8,0,7,11,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335137 : Forces 13 101 13 [2,1,12,8,0,7,11,6,10,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x192d491e3148),(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step335138 : Forces 13 101 13 [2,1,0,8,12,7,11,6,10,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step335139 : Forces 13 101 13 [2,1,0,8,0,7,11,6,10,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step239704 : Forces 13 101 12 [2,1,0,8,0,7,11,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step335136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335137⟩, True.intro⟩, step335138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239705 : Forces 13 101 12 [2,1,0,8,0,7,0,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step157199 : Forces 13 101 11 [2,1,0,8,0,7,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step239701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239702⟩, True.intro⟩, step239703⟩, True.intro⟩, step239704⟩, True.intro⟩, True.intro⟩, step239705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239706 : Forces 13 101 12 [2,1,0,8,0,7,0,6,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step239707 : Forces 13 101 12 [2,1,11,8,0,7,0,6,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step239708 : Forces 13 101 12 [2,1,0,8,11,7,0,6,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step335140 : Forces 13 101 13 [2,1,0,8,0,7,11,6,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step335141 : Forces 13 101 13 [2,1,12,8,0,7,11,6,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step335142 : Forces 13 101 13 [2,1,0,8,12,7,11,6,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step335143 : Forces 13 101 13 [2,1,0,8,0,7,11,6,12,10,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step239709 : Forces 13 101 12 [2,1,0,8,0,7,11,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step335140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335141⟩, True.intro⟩, step335142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239710 : Forces 13 101 12 [2,1,0,8,0,7,0,6,11,10,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step157200 : Forces 13 101 11 [2,1,0,8,0,7,0,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step239706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239707⟩, True.intro⟩, step239708⟩, True.intro⟩, step239709⟩, True.intro⟩, step239710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93715 : Forces 13 101 10 [2,1,0,8,0,7,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step157195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157196⟩, True.intro⟩, step157197⟩, True.intro⟩, step157198⟩, True.intro⟩, step157199⟩, step157200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45538 : Forces 13 101 9 [2,1,0,8,0,7,0,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93715
  decide +kernel

theorem step157201 : Forces 13 101 11 [2,1,0,0,8,7,0,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step157202 : Forces 13 101 11 [2,1,10,0,8,7,0,6,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step239711 : Forces 13 101 12 [2,1,0,10,8,7,0,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step239712 : Forces 13 101 12 [2,1,11,10,8,7,0,6,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step239713 : Forces 13 101 12 [2,1,0,10,8,7,11,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step335144 : Forces 13 101 13 [2,1,0,10,8,7,0,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step335145 : Forces 13 101 13 [2,1,12,10,8,7,0,6,11,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step335146 : Forces 13 101 13 [2,1,0,10,8,7,12,6,11,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step335147 : Forces 13 101 13 [2,1,0,10,8,7,0,6,11,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step239714 : Forces 13 101 12 [2,1,0,10,8,7,0,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step335144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335146⟩, True.intro⟩, True.intro⟩, step335147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335148 : Forces 13 101 13 [2,1,0,10,8,7,0,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step335149 : Forces 13 101 13 [2,1,12,10,8,7,0,6,0,11,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step335150 : Forces 13 101 13 [2,1,0,10,8,7,12,6,0,11,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step335151 : Forces 13 101 13 [2,1,0,10,8,7,0,6,12,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step239715 : Forces 13 101 12 [2,1,0,10,8,7,0,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step335148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335150⟩, True.intro⟩, step335151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157203 : Forces 13 101 11 [2,1,0,10,8,7,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239713⟩, True.intro⟩, step239714⟩, step239715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239716 : Forces 13 101 12 [2,1,0,0,8,7,10,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step239717 : Forces 13 101 12 [2,1,11,0,8,7,10,6,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step335152 : Forces 13 101 13 [2,1,0,11,8,7,10,6,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step335153 : Forces 13 101 13 [2,1,12,11,8,7,10,6,0,0,5,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step335154 : Forces 13 101 13 [2,1,0,11,8,7,10,6,12,0,5,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step335155 : Forces 13 101 13 [2,1,0,11,8,7,10,6,0,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step239718 : Forces 13 101 12 [2,1,0,11,8,7,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step335152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335154⟩, step335155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239719 : Forces 13 101 12 [2,1,0,0,8,7,10,6,11,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step239720 : Forces 13 101 12 [2,1,0,0,8,7,10,6,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157204 : Forces 13 101 11 [2,1,0,0,8,7,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239717⟩, step239718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239719⟩, step239720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239721 : Forces 13 101 12 [2,1,0,0,8,7,0,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step239722 : Forces 13 101 12 [2,1,11,0,8,7,0,6,10,0,5,4] [] Required := by
  refine priced 10005 [(556,p 0xc98a48c520a92730939478c41862083102),(1111,p 0x16a50839c2108),(555,p 0x16a50739c2108),(1111,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step335156 : Forces 13 101 13 [2,1,0,11,8,7,0,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step335157 : Forces 13 101 13 [2,1,12,11,8,7,0,6,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step335158 : Forces 13 101 13 [2,1,0,11,8,7,12,6,10,0,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step396849 : Forces 13 101 14 [2,1,0,11,8,7,0,6,10,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step396850 : Forces 13 101 14 [2,1,13,11,8,7,0,6,10,12,5,4] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step396851 : Forces 13 101 14 [2,1,0,11,8,7,13,6,10,12,5,4] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step335159 : Forces 13 101 13 [2,1,0,11,8,7,0,6,10,12,5,4] [] Required := by
  refine splitGap ?_ step396849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239723 : Forces 13 101 12 [2,1,0,11,8,7,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step335156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335158⟩, True.intro⟩, True.intro⟩, step335159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335160 : Forces 13 101 13 [2,1,0,0,8,7,11,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335161 : Forces 13 101 13 [2,1,12,0,8,7,11,6,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step335162 : Forces 13 101 13 [2,1,0,12,8,7,11,6,10,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step335163 : Forces 13 101 13 [2,1,0,0,8,7,11,6,10,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step239724 : Forces 13 101 12 [2,1,0,0,8,7,11,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step335160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335161⟩, step335162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239725 : Forces 13 101 12 [2,1,0,0,8,7,0,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step157205 : Forces 13 101 11 [2,1,0,0,8,7,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step239721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239722⟩, step239723⟩, True.intro⟩, True.intro⟩, step239724⟩, True.intro⟩, True.intro⟩, step239725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157206 : Forces 13 101 11 [2,1,0,0,8,7,0,6,0,10,5,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step93716 : Forces 13 101 10 [2,1,0,0,8,7,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step157201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157202⟩, step157203⟩, True.intro⟩, True.intro⟩, step157204⟩, True.intro⟩, step157205⟩, step157206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45539 : Forces 13 101 9 [2,1,0,0,8,7,0,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93716
  decide +kernel

theorem step157207 : Forces 13 101 11 [2,1,0,0,0,7,8,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step157208 : Forces 13 101 11 [2,1,10,0,0,7,8,6,0,0,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x32992940949c6922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step239726 : Forces 13 101 12 [2,1,0,10,0,7,8,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step239727 : Forces 13 101 12 [2,1,11,10,0,7,8,6,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step239728 : Forces 13 101 12 [2,1,0,10,11,7,8,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step335164 : Forces 13 101 13 [2,1,0,10,0,7,8,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335165 : Forces 13 101 13 [2,1,12,10,0,7,8,6,11,0,5,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step396852 : Forces 13 101 14 [2,1,0,10,12,7,8,6,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396853 : Forces 13 101 14 [2,1,13,10,12,7,8,6,11,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step396854 : Forces 13 101 14 [2,1,0,10,12,7,8,6,11,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step335166 : Forces 13 101 13 [2,1,0,10,12,7,8,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step396852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335167 : Forces 13 101 13 [2,1,0,10,0,7,8,6,11,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step239729 : Forces 13 101 12 [2,1,0,10,0,7,8,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step335164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335165⟩, True.intro⟩, step335166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335168 : Forces 13 101 13 [2,1,0,10,0,7,8,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step335169 : Forces 13 101 13 [2,1,12,10,0,7,8,6,0,11,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step396855 : Forces 13 101 14 [2,1,0,10,12,7,8,6,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step396856 : Forces 13 101 14 [2,1,13,10,12,7,8,6,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step396857 : Forces 13 101 14 [2,1,0,10,12,7,8,6,13,11,5,4] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step335170 : Forces 13 101 13 [2,1,0,10,12,7,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step396855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335171 : Forces 13 101 13 [2,1,0,10,0,7,8,6,12,11,5,4] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step239730 : Forces 13 101 12 [2,1,0,10,0,7,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step335168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335169⟩, True.intro⟩, step335170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157209 : Forces 13 101 11 [2,1,0,10,0,7,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239727⟩, True.intro⟩, step239728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239729⟩, step239730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239731 : Forces 13 101 12 [2,1,0,0,10,7,8,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step239732 : Forces 13 101 12 [2,1,11,0,10,7,8,6,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step239733 : Forces 13 101 12 [2,1,0,11,10,7,8,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step239734 : Forces 13 101 12 [2,1,0,0,10,7,8,6,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step335172 : Forces 13 101 13 [2,1,0,0,10,7,8,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step335173 : Forces 13 101 13 [2,1,12,0,10,7,8,6,0,11,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step396858 : Forces 13 101 14 [2,1,0,12,10,7,8,6,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step396859 : Forces 13 101 14 [2,1,13,12,10,7,8,6,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step396860 : Forces 13 101 14 [2,1,0,12,10,7,8,6,13,11,5,4] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step335174 : Forces 13 101 13 [2,1,0,12,10,7,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step396858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335175 : Forces 13 101 13 [2,1,0,0,10,7,8,6,12,11,5,4] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step239735 : Forces 13 101 12 [2,1,0,0,10,7,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step335172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335173⟩, step335174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157210 : Forces 13 101 11 [2,1,0,0,10,7,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239732⟩, step239733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239734⟩, step239735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239736 : Forces 13 101 12 [2,1,0,0,0,7,8,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step239737 : Forces 13 101 12 [2,1,11,0,0,7,8,6,10,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step335176 : Forces 13 101 13 [2,1,0,11,0,7,8,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335177 : Forces 13 101 13 [2,1,12,11,0,7,8,6,10,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step396861 : Forces 13 101 14 [2,1,0,11,12,7,8,6,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396862 : Forces 13 101 14 [2,1,13,11,12,7,8,6,10,0,5,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step396863 : Forces 13 101 14 [2,1,0,11,12,7,8,6,10,13,5,4] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step335178 : Forces 13 101 13 [2,1,0,11,12,7,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step396861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335179 : Forces 13 101 13 [2,1,0,11,0,7,8,6,10,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step239738 : Forces 13 101 12 [2,1,0,11,0,7,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step335176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335177⟩, True.intro⟩, step335178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335180 : Forces 13 101 13 [2,1,0,0,11,7,8,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335181 : Forces 13 101 13 [2,1,12,0,11,7,8,6,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step396864 : Forces 13 101 14 [2,1,0,12,11,7,8,6,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396865 : Forces 13 101 14 [2,1,13,12,11,7,8,6,10,0,5,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step396866 : Forces 13 101 14 [2,1,0,12,11,7,8,6,10,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step335182 : Forces 13 101 13 [2,1,0,12,11,7,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step396864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335183 : Forces 13 101 13 [2,1,0,0,11,7,8,6,10,12,5,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step239739 : Forces 13 101 12 [2,1,0,0,11,7,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step335180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335181⟩, step335182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239740 : Forces 13 101 12 [2,1,0,0,0,7,8,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step157211 : Forces 13 101 11 [2,1,0,0,0,7,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step239736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239737⟩, step239738⟩, step239739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157212 : Forces 13 101 11 [2,1,0,0,0,7,8,6,0,10,5,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step93717 : Forces 13 101 10 [2,1,0,0,0,7,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step157207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157208⟩, step157209⟩, step157210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157211⟩, step157212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45540 : Forces 13 101 9 [2,1,0,0,0,7,8,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93717
  decide +kernel

theorem step157213 : Forces 13 101 11 [2,1,0,0,0,7,0,6,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step157214 : Forces 13 101 11 [2,1,10,0,0,7,0,6,8,0,5,4] [] Required := by
  refine priced 2 [(1,p 0x5a941ce7162108),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step239741 : Forces 13 101 12 [2,1,0,10,0,7,0,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step239742 : Forces 13 101 12 [2,1,11,10,0,7,0,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step335184 : Forces 13 101 13 [2,1,0,10,11,7,0,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step335185 : Forces 13 101 13 [2,1,12,10,11,7,0,6,8,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730739439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step335186 : Forces 13 101 13 [2,1,0,10,11,7,12,6,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step335187 : Forces 13 101 13 [2,1,0,10,11,7,0,6,8,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step239743 : Forces 13 101 12 [2,1,0,10,11,7,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step335184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335186⟩, True.intro⟩, True.intro⟩, step335187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335188 : Forces 13 101 13 [2,1,0,10,0,7,11,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335189 : Forces 13 101 13 [2,1,12,10,0,7,11,6,8,0,5,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step396867 : Forces 13 101 14 [2,1,0,10,12,7,11,6,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396868 : Forces 13 101 14 [2,1,13,10,12,7,11,6,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step396869 : Forces 13 101 14 [2,1,0,10,12,7,11,6,8,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step335190 : Forces 13 101 13 [2,1,0,10,12,7,11,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step396867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335191 : Forces 13 101 13 [2,1,0,10,0,7,11,6,8,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step239744 : Forces 13 101 12 [2,1,0,10,0,7,11,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step335188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335189⟩, True.intro⟩, step335190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239745 : Forces 13 101 12 [2,1,0,10,0,7,0,6,8,11,5,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step157215 : Forces 13 101 11 [2,1,0,10,0,7,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step239741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239742⟩, True.intro⟩, step239743⟩, True.intro⟩, step239744⟩, True.intro⟩, True.intro⟩, step239745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239746 : Forces 13 101 12 [2,1,0,0,10,7,0,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step239747 : Forces 13 101 12 [2,1,11,0,10,7,0,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step335192 : Forces 13 101 13 [2,1,0,11,10,7,0,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step335193 : Forces 13 101 13 [2,1,12,11,10,7,0,6,8,0,5,4] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step335194 : Forces 13 101 13 [2,1,0,11,10,7,12,6,8,0,5,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step335195 : Forces 13 101 13 [2,1,0,11,10,7,0,6,8,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step239748 : Forces 13 101 12 [2,1,0,11,10,7,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step335192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335194⟩, True.intro⟩, True.intro⟩, step335195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239749 : Forces 13 101 12 [2,1,0,0,10,7,11,6,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step239750 : Forces 13 101 12 [2,1,0,0,10,7,0,6,8,11,5,4] [] Required := by
  refine priced 17 [(1,p 0x1524e610728d2c518828c2),(1,p 0x1324e610728d2c518820c2)] ?_
  decide +kernel

theorem step157216 : Forces 13 101 11 [2,1,0,0,10,7,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step239746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239747⟩, step239748⟩, True.intro⟩, True.intro⟩, step239749⟩, True.intro⟩, True.intro⟩, step239750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239751 : Forces 13 101 12 [2,1,0,0,0,7,10,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step239752 : Forces 13 101 12 [2,1,11,0,0,7,10,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step335196 : Forces 13 101 13 [2,1,0,11,0,7,10,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335197 : Forces 13 101 13 [2,1,12,11,0,7,10,6,8,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step335198 : Forces 13 101 13 [2,1,0,11,12,7,10,6,8,0,5,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step335199 : Forces 13 101 13 [2,1,0,11,0,7,10,6,8,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step239753 : Forces 13 101 12 [2,1,0,11,0,7,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step335196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335197⟩, True.intro⟩, step335198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335200 : Forces 13 101 13 [2,1,0,0,11,7,10,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335201 : Forces 13 101 13 [2,1,12,0,11,7,10,6,8,0,5,4] [] Required := by
  refine priced 10000 [(3333,p 0xc5282108),(6667,p 0x2108)] ?_
  decide +kernel

theorem step335202 : Forces 13 101 13 [2,1,0,12,11,7,10,6,8,0,5,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step335203 : Forces 13 101 13 [2,1,0,0,11,7,10,6,8,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step239754 : Forces 13 101 12 [2,1,0,0,11,7,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step335200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335201⟩, step335202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239755 : Forces 13 101 12 [2,1,0,0,0,7,10,6,8,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157217 : Forces 13 101 11 [2,1,0,0,0,7,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step239751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239752⟩, step239753⟩, step239754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157218 : Forces 13 101 11 [2,1,0,0,0,7,0,6,8,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93718 : Forces 13 101 10 [2,1,0,0,0,7,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step157213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157214⟩, step157215⟩, step157216⟩, True.intro⟩, step157217⟩, True.intro⟩, True.intro⟩, step157218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45541 : Forces 13 101 9 [2,1,0,0,0,7,0,6,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93718
  decide +kernel

theorem step157219 : Forces 13 101 11 [2,1,0,0,0,7,0,6,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step157220 : Forces 13 101 11 [2,1,10,0,0,7,0,6,0,8,5,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step239756 : Forces 13 101 12 [2,1,0,10,0,7,0,6,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step239757 : Forces 13 101 12 [2,1,11,10,0,7,0,6,0,8,5,4] [] Required := by
  refine priced 10000 [(769,p 0xc9694111ce61a3148),(2308,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step335204 : Forces 13 101 13 [2,1,0,10,11,7,0,6,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step335205 : Forces 13 101 13 [2,1,12,10,11,7,0,6,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step335206 : Forces 13 101 13 [2,1,0,10,11,7,12,6,0,8,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step335207 : Forces 13 101 13 [2,1,0,10,11,7,0,6,12,8,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step239758 : Forces 13 101 12 [2,1,0,10,11,7,0,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step335204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335206⟩, True.intro⟩, step335207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239759 : Forces 13 101 12 [2,1,0,10,0,7,11,6,0,8,5,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step239760 : Forces 13 101 12 [2,1,0,10,0,7,0,6,11,8,5,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step157221 : Forces 13 101 11 [2,1,0,10,0,7,0,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step239756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239757⟩, True.intro⟩, step239758⟩, True.intro⟩, step239759⟩, True.intro⟩, step239760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157222 : Forces 13 101 11 [2,1,0,0,10,7,0,6,0,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step157223 : Forces 13 101 11 [2,1,0,0,0,7,10,6,0,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step157224 : Forces 13 101 11 [2,1,0,0,0,7,0,6,10,8,5,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93719 : Forces 13 101 10 [2,1,0,0,0,7,0,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step157219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157220⟩, step157221⟩, step157222⟩, True.intro⟩, step157223⟩, True.intro⟩, step157224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45542 : Forces 13 101 9 [2,1,0,0,0,7,0,6,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step93719
  decide +kernel

theorem step20068 : Forces 13 101 8 [2,1,0,0,0,7,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step45536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45537⟩, step45538⟩, step45539⟩, True.intro⟩, step45540⟩, True.intro⟩, step45541⟩, step45542⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
