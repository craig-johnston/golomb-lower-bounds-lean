import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96163 : Forces 13 101 10 [3,1,0,0,7,0,0,5,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step96164 : Forces 13 101 10 [3,1,9,0,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a523c63182108)] ?_
  decide +kernel

theorem step160885 : Forces 13 101 11 [3,1,0,9,7,0,0,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step160886 : Forces 13 101 11 [3,1,10,9,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step245501 : Forces 13 101 12 [3,1,0,9,7,10,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step245502 : Forces 13 101 12 [3,1,11,9,7,10,0,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step245503 : Forces 13 101 12 [3,1,0,9,7,10,11,5,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step245504 : Forces 13 101 12 [3,1,0,9,7,10,0,5,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step245505 : Forces 13 101 12 [3,1,0,9,7,10,0,5,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step160887 : Forces 13 101 11 [3,1,0,9,7,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245503⟩, True.intro⟩, step245504⟩, step245505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245506 : Forces 13 101 12 [3,1,0,9,7,0,10,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step245507 : Forces 13 101 12 [3,1,11,9,7,0,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step341574 : Forces 13 101 13 [3,1,0,9,7,11,10,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341575 : Forces 13 101 13 [3,1,12,9,7,11,10,5,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step341576 : Forces 13 101 13 [3,1,0,9,7,11,10,5,12,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step341577 : Forces 13 101 13 [3,1,0,9,7,11,10,5,0,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step245508 : Forces 13 101 12 [3,1,0,9,7,11,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step341574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341576⟩, step341577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245509 : Forces 13 101 12 [3,1,0,9,7,0,10,5,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step341578 : Forces 13 101 13 [3,1,0,9,7,0,10,5,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step341579 : Forces 13 101 13 [3,1,12,9,7,0,10,5,0,11,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step341580 : Forces 13 101 13 [3,1,0,9,7,12,10,5,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step341581 : Forces 13 101 13 [3,1,0,9,7,0,10,5,12,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step245510 : Forces 13 101 12 [3,1,0,9,7,0,10,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step341578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341579⟩, True.intro⟩, True.intro⟩, step341580⟩, True.intro⟩, True.intro⟩, step341581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160888 : Forces 13 101 11 [3,1,0,9,7,0,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245507⟩, True.intro⟩, True.intro⟩, step245508⟩, True.intro⟩, True.intro⟩, step245509⟩, step245510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245511 : Forces 13 101 12 [3,1,0,9,7,0,0,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step245512 : Forces 13 101 12 [3,1,11,9,7,0,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step341582 : Forces 13 101 13 [3,1,0,9,7,11,0,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341583 : Forces 13 101 13 [3,1,12,9,7,11,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step341584 : Forces 13 101 13 [3,1,0,9,7,11,12,5,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step341585 : Forces 13 101 13 [3,1,0,9,7,11,0,5,10,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step245513 : Forces 13 101 12 [3,1,0,9,7,11,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step341582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341584⟩, True.intro⟩, True.intro⟩, step341585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245514 : Forces 13 101 12 [3,1,0,9,7,0,11,5,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step245515 : Forces 13 101 12 [3,1,0,9,7,0,0,5,10,11,6,2] [] Required := by
  refine priced 10001 [(769,p 0x154c831439882c518828c2),(385,p 0x1344731431882c518820c2)] ?_
  decide +kernel

theorem step160889 : Forces 13 101 11 [3,1,0,9,7,0,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step245511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245512⟩, True.intro⟩, True.intro⟩, step245513⟩, step245514⟩, True.intro⟩, True.intro⟩, step245515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160890 : Forces 13 101 11 [3,1,0,9,7,0,0,5,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step96165 : Forces 13 101 10 [3,1,0,9,7,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step160885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160886⟩, True.intro⟩, True.intro⟩, step160887⟩, step160888⟩, True.intro⟩, step160889⟩, step160890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160891 : Forces 13 101 11 [3,1,0,0,7,9,0,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step341586 : Forces 13 101 13 [3,1,10,0,7,9,0,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step341587 : Forces 13 101 13 [3,1,10,12,7,9,0,5,0,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x1964b4a0990730839439c8)] ?_
  decide +kernel

theorem step341588 : Forces 13 101 13 [3,1,10,0,7,9,12,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step341589 : Forces 13 101 13 [3,1,10,0,7,9,0,5,12,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step400071 : Forces 13 101 14 [3,1,10,0,7,9,0,5,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step400072 : Forces 13 101 14 [3,1,10,13,7,9,0,5,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step400073 : Forces 13 101 14 [3,1,10,0,7,9,13,5,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step400074 : Forces 13 101 14 [3,1,10,0,7,9,0,5,13,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step341590 : Forces 13 101 13 [3,1,10,0,7,9,0,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step400071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400072⟩, True.intro⟩, True.intro⟩, step400073⟩, True.intro⟩, step400074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245516 : Forces 13 101 12 [3,1,10,0,7,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step341586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step341587⟩, True.intro⟩, True.intro⟩, step341588⟩, True.intro⟩, step341589⟩, step341590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160892 : Forces 13 101 11 [3,1,10,0,7,9,0,5,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step245516
  decide +kernel

theorem step245517 : Forces 13 101 12 [3,1,0,10,7,9,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step245518 : Forces 13 101 12 [3,1,11,10,7,9,0,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step245519 : Forces 13 101 12 [3,1,0,10,7,9,11,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step245520 : Forces 13 101 12 [3,1,0,10,7,9,0,5,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step245521 : Forces 13 101 12 [3,1,0,10,7,9,0,5,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step160893 : Forces 13 101 11 [3,1,0,10,7,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245519⟩, True.intro⟩, step245520⟩, step245521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245522 : Forces 13 101 12 [3,1,0,0,7,9,10,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step245523 : Forces 13 101 12 [3,1,11,0,7,9,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step341591 : Forces 13 101 13 [3,1,0,11,7,9,10,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341592 : Forces 13 101 13 [3,1,12,11,7,9,10,5,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step341593 : Forces 13 101 13 [3,1,0,11,7,9,10,5,12,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step341594 : Forces 13 101 13 [3,1,0,11,7,9,10,5,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step245524 : Forces 13 101 12 [3,1,0,11,7,9,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step341591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341593⟩, step341594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245525 : Forces 13 101 12 [3,1,0,0,7,9,10,5,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step245526 : Forces 13 101 12 [3,1,0,0,7,9,10,5,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step160894 : Forces 13 101 11 [3,1,0,0,7,9,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245523⟩, step245524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245525⟩, step245526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245527 : Forces 13 101 12 [3,1,0,0,7,9,0,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step245528 : Forces 13 101 12 [3,1,11,0,7,9,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step341595 : Forces 13 101 13 [3,1,0,11,7,9,0,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341596 : Forces 13 101 13 [3,1,12,11,7,9,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step341597 : Forces 13 101 13 [3,1,0,11,7,9,12,5,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step341598 : Forces 13 101 13 [3,1,0,11,7,9,0,5,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step245529 : Forces 13 101 12 [3,1,0,11,7,9,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step341595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341597⟩, True.intro⟩, True.intro⟩, step341598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245530 : Forces 13 101 12 [3,1,0,0,7,9,11,5,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step341599 : Forces 13 101 13 [3,1,0,0,7,9,0,5,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step341600 : Forces 13 101 13 [3,1,12,0,7,9,0,5,10,11,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step341601 : Forces 13 101 13 [3,1,0,12,7,9,0,5,10,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step341602 : Forces 13 101 13 [3,1,0,0,7,9,12,5,10,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step245531 : Forces 13 101 12 [3,1,0,0,7,9,0,5,10,11,6,2] [] Required := by
  refine splitGap ?_ step341599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341600⟩, step341601⟩, True.intro⟩, True.intro⟩, step341602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160895 : Forces 13 101 11 [3,1,0,0,7,9,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step245527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245528⟩, step245529⟩, True.intro⟩, True.intro⟩, step245530⟩, True.intro⟩, True.intro⟩, step245531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160896 : Forces 13 101 11 [3,1,0,0,7,9,0,5,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step96166 : Forces 13 101 10 [3,1,0,0,7,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step160891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160892⟩, step160893⟩, True.intro⟩, True.intro⟩, step160894⟩, True.intro⟩, step160895⟩, step160896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160897 : Forces 13 101 11 [3,1,0,0,7,0,9,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step160898 : Forces 13 101 11 [3,1,10,0,7,0,9,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step245532 : Forces 13 101 12 [3,1,0,10,7,0,9,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step245533 : Forces 13 101 12 [3,1,11,10,7,0,9,5,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x195ca4a04a4e4473143188)] ?_
  decide +kernel

theorem step341603 : Forces 13 101 13 [3,1,0,10,7,11,9,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341604 : Forces 13 101 13 [3,1,12,10,7,11,9,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step341605 : Forces 13 101 13 [3,1,0,10,7,11,9,5,12,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step341606 : Forces 13 101 13 [3,1,0,10,7,11,9,5,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step245534 : Forces 13 101 12 [3,1,0,10,7,11,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step341603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341605⟩, step341606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341607 : Forces 13 101 13 [3,1,0,10,7,0,9,5,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step341608 : Forces 13 101 13 [3,1,12,10,7,0,9,5,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step400075 : Forces 13 101 14 [3,1,0,10,7,12,9,5,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400076 : Forces 13 101 14 [3,1,13,10,7,12,9,5,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step400077 : Forces 13 101 14 [3,1,0,10,7,12,9,5,11,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step341609 : Forces 13 101 13 [3,1,0,10,7,12,9,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step400075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341610 : Forces 13 101 13 [3,1,0,10,7,0,9,5,11,12,6,2] [] Required := by
  refine priced 28 [(1,p 0x4c831441882c518828c2),(2,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step245535 : Forces 13 101 12 [3,1,0,10,7,0,9,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step341607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341608⟩, True.intro⟩, True.intro⟩, step341609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245536 : Forces 13 101 12 [3,1,0,10,7,0,9,5,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step160899 : Forces 13 101 11 [3,1,0,10,7,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245533⟩, True.intro⟩, True.intro⟩, step245534⟩, True.intro⟩, True.intro⟩, step245535⟩, step245536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245537 : Forces 13 101 12 [3,1,0,0,7,10,9,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step245538 : Forces 13 101 12 [3,1,11,0,7,10,9,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step341611 : Forces 13 101 13 [3,1,0,11,7,10,9,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step341612 : Forces 13 101 13 [3,1,12,11,7,10,9,5,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step341613 : Forces 13 101 13 [3,1,0,11,7,10,9,5,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step341614 : Forces 13 101 13 [3,1,0,11,7,10,9,5,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step245539 : Forces 13 101 12 [3,1,0,11,7,10,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step341611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341613⟩, step341614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341615 : Forces 13 101 13 [3,1,0,0,7,10,9,5,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step341616 : Forces 13 101 13 [3,1,12,0,7,10,9,5,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step341617 : Forces 13 101 13 [3,1,0,12,7,10,9,5,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step341618 : Forces 13 101 13 [3,1,0,0,7,10,9,5,11,12,6,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step245540 : Forces 13 101 12 [3,1,0,0,7,10,9,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step341615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341616⟩, step341617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245541 : Forces 13 101 12 [3,1,0,0,7,10,9,5,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step160900 : Forces 13 101 11 [3,1,0,0,7,10,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245538⟩, step245539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245540⟩, step245541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245542 : Forces 13 101 12 [3,1,0,0,7,0,9,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step245543 : Forces 13 101 12 [3,1,11,0,7,0,9,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step341619 : Forces 13 101 13 [3,1,0,11,7,0,9,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step341620 : Forces 13 101 13 [3,1,12,11,7,0,9,5,10,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step400078 : Forces 13 101 14 [3,1,0,11,7,12,9,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400079 : Forces 13 101 14 [3,1,13,11,7,12,9,5,10,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step400080 : Forces 13 101 14 [3,1,0,11,7,12,9,5,10,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step341621 : Forces 13 101 13 [3,1,0,11,7,12,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step400078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341622 : Forces 13 101 13 [3,1,0,11,7,0,9,5,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step245544 : Forces 13 101 12 [3,1,0,11,7,0,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step341619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341620⟩, True.intro⟩, True.intro⟩, step341621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341623 : Forces 13 101 13 [3,1,0,0,7,11,9,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step341624 : Forces 13 101 13 [3,1,12,0,7,11,9,5,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step400081 : Forces 13 101 14 [3,1,0,12,7,11,9,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400082 : Forces 13 101 14 [3,1,13,12,7,11,9,5,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step400083 : Forces 13 101 14 [3,1,0,12,7,11,9,5,10,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step341625 : Forces 13 101 13 [3,1,0,12,7,11,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step400081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341626 : Forces 13 101 13 [3,1,0,0,7,11,9,5,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step245545 : Forces 13 101 12 [3,1,0,0,7,11,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step341623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341624⟩, step341625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245546 : Forces 13 101 12 [3,1,0,0,7,0,9,5,10,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step160901 : Forces 13 101 11 [3,1,0,0,7,0,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step245542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245543⟩, step245544⟩, True.intro⟩, step245545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245547 : Forces 13 101 12 [3,1,0,0,7,0,9,5,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step245548 : Forces 13 101 12 [3,1,11,0,7,0,9,5,0,10,6,2] [] Required := by
  refine priced 5 [(1,p 0x264a503c63142908),(1,p 0x99294063182908),(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step245549 : Forces 13 101 12 [3,1,0,11,7,0,9,5,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step245550 : Forces 13 101 12 [3,1,0,0,7,11,9,5,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step245551 : Forces 13 101 12 [3,1,0,0,7,0,9,5,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step160902 : Forces 13 101 11 [3,1,0,0,7,0,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step245547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245548⟩, step245549⟩, True.intro⟩, step245550⟩, True.intro⟩, True.intro⟩, step245551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96167 : Forces 13 101 10 [3,1,0,0,7,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step160897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160898⟩, step160899⟩, True.intro⟩, step160900⟩, True.intro⟩, True.intro⟩, step160901⟩, step160902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160903 : Forces 13 101 11 [3,1,0,0,7,0,0,5,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step160904 : Forces 13 101 11 [3,1,10,0,7,0,0,5,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step245552 : Forces 13 101 12 [3,1,0,10,7,0,0,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step245553 : Forces 13 101 12 [3,1,11,10,7,0,0,5,9,0,6,2] [] Required := by
  refine priced 10003 [(1429,p 0x19314914a4134473143188),(1428,p 0x1e318c)] ?_
  decide +kernel

theorem step341627 : Forces 13 101 13 [3,1,0,10,7,11,0,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341628 : Forces 13 101 13 [3,1,12,10,7,11,0,5,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step341629 : Forces 13 101 13 [3,1,0,10,7,11,12,5,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step341630 : Forces 13 101 13 [3,1,0,10,7,11,0,5,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step245554 : Forces 13 101 12 [3,1,0,10,7,11,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step341627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341629⟩, True.intro⟩, True.intro⟩, step341630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341631 : Forces 13 101 13 [3,1,0,10,7,0,11,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step341632 : Forces 13 101 13 [3,1,12,10,7,0,11,5,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step400084 : Forces 13 101 14 [3,1,0,10,7,12,11,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400085 : Forces 13 101 14 [3,1,13,10,7,12,11,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400086 : Forces 13 101 14 [3,1,0,10,7,12,11,5,9,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step341633 : Forces 13 101 13 [3,1,0,10,7,12,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step400084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341634 : Forces 13 101 13 [3,1,0,10,7,0,11,5,9,12,6,2] [] Required := by
  refine priced 28 [(1,p 0x4c831441882c518828c2),(2,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step245555 : Forces 13 101 12 [3,1,0,10,7,0,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step341631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341632⟩, True.intro⟩, True.intro⟩, step341633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245556 : Forces 13 101 12 [3,1,0,10,7,0,0,5,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step160905 : Forces 13 101 11 [3,1,0,10,7,0,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step245552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245553⟩, True.intro⟩, True.intro⟩, step245554⟩, step245555⟩, True.intro⟩, True.intro⟩, step245556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245557 : Forces 13 101 12 [3,1,0,0,7,10,0,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step245558 : Forces 13 101 12 [3,1,11,0,7,10,0,5,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step341635 : Forces 13 101 13 [3,1,0,11,7,10,0,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step341636 : Forces 13 101 13 [3,1,12,11,7,10,0,5,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step341637 : Forces 13 101 13 [3,1,0,11,7,10,12,5,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step341638 : Forces 13 101 13 [3,1,0,11,7,10,0,5,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step245559 : Forces 13 101 12 [3,1,0,11,7,10,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step341635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341637⟩, True.intro⟩, True.intro⟩, step341638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341639 : Forces 13 101 13 [3,1,0,0,7,10,11,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step341640 : Forces 13 101 13 [3,1,12,0,7,10,11,5,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step400087 : Forces 13 101 14 [3,1,0,12,7,10,11,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400088 : Forces 13 101 14 [3,1,13,12,7,10,11,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400089 : Forces 13 101 14 [3,1,0,12,7,10,11,5,9,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step341641 : Forces 13 101 13 [3,1,0,12,7,10,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step400087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341642 : Forces 13 101 13 [3,1,0,0,7,10,11,5,9,12,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step245560 : Forces 13 101 12 [3,1,0,0,7,10,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step341639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341640⟩, step341641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245561 : Forces 13 101 12 [3,1,0,0,7,10,0,5,9,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step160906 : Forces 13 101 11 [3,1,0,0,7,10,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step245557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245558⟩, step245559⟩, True.intro⟩, True.intro⟩, step245560⟩, True.intro⟩, True.intro⟩, step245561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245562 : Forces 13 101 12 [3,1,0,0,7,0,10,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step245563 : Forces 13 101 12 [3,1,11,0,7,0,10,5,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step341643 : Forces 13 101 13 [3,1,0,11,7,0,10,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step341644 : Forces 13 101 13 [3,1,12,11,7,0,10,5,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step400090 : Forces 13 101 14 [3,1,0,11,7,12,10,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400091 : Forces 13 101 14 [3,1,13,11,7,12,10,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400092 : Forces 13 101 14 [3,1,0,11,7,12,10,5,9,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step341645 : Forces 13 101 13 [3,1,0,11,7,12,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step400090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341646 : Forces 13 101 13 [3,1,0,11,7,0,10,5,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step245564 : Forces 13 101 12 [3,1,0,11,7,0,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step341643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341644⟩, True.intro⟩, True.intro⟩, step341645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341647 : Forces 13 101 13 [3,1,0,0,7,11,10,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step341648 : Forces 13 101 13 [3,1,12,0,7,11,10,5,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step400093 : Forces 13 101 14 [3,1,0,12,7,11,10,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400094 : Forces 13 101 14 [3,1,13,12,7,11,10,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400095 : Forces 13 101 14 [3,1,0,12,7,11,10,5,9,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step341649 : Forces 13 101 13 [3,1,0,12,7,11,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step400093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341650 : Forces 13 101 13 [3,1,0,0,7,11,10,5,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step245565 : Forces 13 101 12 [3,1,0,0,7,11,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step341647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341648⟩, step341649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245566 : Forces 13 101 12 [3,1,0,0,7,0,10,5,9,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step160907 : Forces 13 101 11 [3,1,0,0,7,0,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step245562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245563⟩, step245564⟩, True.intro⟩, step245565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160908 : Forces 13 101 11 [3,1,0,0,7,0,0,5,9,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x2a990628d2c518828c2)] ?_
  decide +kernel

theorem step96168 : Forces 13 101 10 [3,1,0,0,7,0,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step160903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160904⟩, step160905⟩, True.intro⟩, step160906⟩, step160907⟩, True.intro⟩, True.intro⟩, step160908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160909 : Forces 13 101 11 [3,1,0,0,7,0,0,5,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step160910 : Forces 13 101 11 [3,1,10,0,7,0,0,5,0,9,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x4c94a089a318a2c420c2104),(3333,p 0x99294113463142108)] ?_
  decide +kernel

theorem step160911 : Forces 13 101 11 [3,1,0,10,7,0,0,5,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step160912 : Forces 13 101 11 [3,1,0,0,7,10,0,5,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step160913 : Forces 13 101 11 [3,1,0,0,7,0,10,5,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step160914 : Forces 13 101 11 [3,1,0,0,7,0,0,5,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step96169 : Forces 13 101 10 [3,1,0,0,7,0,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step160909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160910⟩, step160911⟩, True.intro⟩, step160912⟩, step160913⟩, True.intro⟩, step160914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46864 : Forces 13 101 9 [3,1,0,0,7,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96164⟩, step96165⟩, True.intro⟩, step96166⟩, step96167⟩, True.intro⟩, step96168⟩, step96169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20454 : Forces 13 101 8 [3,1,0,0,7,0,0,5,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46864
  decide +kernel

end Pure13L101
