import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31483 : Forces 14 118 11 [1,3,0,6,8,0,0,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step31484 : Forces 14 118 11 [1,3,10,6,8,0,0,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step31485 : Forces 14 118 11 [1,3,0,6,8,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x6db6cb4a0a92730839441c834618830c2),(834,p 0x195494a439ce)] ?_
  decide +kernel

theorem step57726 : Forces 14 118 12 [1,3,0,6,8,0,10,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step57727 : Forces 14 118 12 [1,3,11,6,8,0,10,9,0,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step57728 : Forces 14 118 12 [1,3,0,6,8,11,10,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step98816 : Forces 14 118 13 [1,3,0,6,8,0,10,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step98817 : Forces 14 118 13 [1,3,12,6,8,0,10,9,11,0,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step98818 : Forces 14 118 13 [1,3,0,6,8,12,10,9,11,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step98819 : Forces 14 118 13 [1,3,0,6,8,0,10,9,11,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step98820 : Forces 14 118 13 [1,3,0,6,8,0,10,9,11,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step57729 : Forces 14 118 12 [1,3,0,6,8,0,10,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step98816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98817⟩, True.intro⟩, True.intro⟩, step98818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98819⟩, step98820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98821 : Forces 14 118 13 [1,3,0,6,8,0,10,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step98822 : Forces 14 118 13 [1,3,12,6,8,0,10,9,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step98823 : Forces 14 118 13 [1,3,0,6,8,12,10,9,0,11,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step98824 : Forces 14 118 13 [1,3,0,6,8,0,10,9,12,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step98825 : Forces 14 118 13 [1,3,0,6,8,0,10,9,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step57730 : Forces 14 118 12 [1,3,0,6,8,0,10,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step98821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98822⟩, True.intro⟩, True.intro⟩, step98823⟩, True.intro⟩, True.intro⟩, step98824⟩, True.intro⟩, step98825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98826 : Forces 14 118 13 [1,3,0,6,8,0,10,9,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step98827 : Forces 14 118 13 [1,3,12,6,8,0,10,9,0,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step139816 : Forces 14 118 14 [1,3,0,6,8,12,10,9,0,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step139817 : Forces 14 118 14 [1,3,13,6,8,12,10,9,0,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step139818 : Forces 14 118 14 [1,3,0,6,8,12,10,9,13,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step139819 : Forces 14 118 14 [1,3,0,6,8,12,10,9,0,13,11,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step98828 : Forces 14 118 13 [1,3,0,6,8,12,10,9,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step139816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139818⟩, step139819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139820 : Forces 14 118 14 [1,3,0,6,8,0,10,9,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step139821 : Forces 14 118 14 [1,3,13,6,8,0,10,9,12,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step139822 : Forces 14 118 14 [1,3,0,6,8,13,10,9,12,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step139823 : Forces 14 118 14 [1,3,0,6,8,0,10,9,12,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step98829 : Forces 14 118 13 [1,3,0,6,8,0,10,9,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step139820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139821⟩, True.intro⟩, True.intro⟩, step139822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139824 : Forces 14 118 14 [1,3,0,6,8,0,10,9,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step139825 : Forces 14 118 14 [1,3,13,6,8,0,10,9,0,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step139826 : Forces 14 118 14 [1,3,0,6,8,13,10,9,0,12,11,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step139827 : Forces 14 118 14 [1,3,0,6,8,0,10,9,13,12,11,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step98830 : Forces 14 118 13 [1,3,0,6,8,0,10,9,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step139824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139825⟩, True.intro⟩, True.intro⟩, step139826⟩, True.intro⟩, True.intro⟩, step139827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57731 : Forces 14 118 12 [1,3,0,6,8,0,10,9,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step98826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98827⟩, True.intro⟩, True.intro⟩, step98828⟩, True.intro⟩, True.intro⟩, step98829⟩, step98830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31486 : Forces 14 118 11 [1,3,0,6,8,0,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step57726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57727⟩, True.intro⟩, True.intro⟩, step57728⟩, True.intro⟩, True.intro⟩, step57729⟩, step57730⟩, step57731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57732 : Forces 14 118 12 [1,3,0,6,8,0,0,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step57733 : Forces 14 118 12 [1,3,11,6,8,0,0,9,10,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step57734 : Forces 14 118 12 [1,3,0,6,8,11,0,9,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step98831 : Forces 14 118 13 [1,3,0,6,8,0,11,9,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step98832 : Forces 14 118 13 [1,3,12,6,8,0,11,9,10,0,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step98833 : Forces 14 118 13 [1,3,0,6,8,12,11,9,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step98834 : Forces 14 118 13 [1,3,0,6,8,0,11,9,10,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step98835 : Forces 14 118 13 [1,3,0,6,8,0,11,9,10,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step57735 : Forces 14 118 12 [1,3,0,6,8,0,11,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step98831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98832⟩, True.intro⟩, True.intro⟩, step98833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98834⟩, step98835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57736 : Forces 14 118 12 [1,3,0,6,8,0,0,9,10,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step98836 : Forces 14 118 13 [1,3,0,6,8,0,0,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step98837 : Forces 14 118 13 [1,3,12,6,8,0,0,9,10,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step139828 : Forces 14 118 14 [1,3,0,6,8,12,0,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step139829 : Forces 14 118 14 [1,3,13,6,8,12,0,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step175802 : Forces 14 118 16 [1,3,0,6,8,12,13,9,10,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175803 : Forces 14 118 16 [1,3,15,6,8,12,13,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step175804 : Forces 14 118 16 [1,3,0,6,8,12,13,9,10,15,11,5,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step165155 : Forces 14 118 15 [1,3,0,6,8,12,13,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step175802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139830 : Forces 14 118 14 [1,3,0,6,8,12,13,9,10,0,11,5,2] [] Required := by
  refine advance 3 5 ?_ step165155
  decide +kernel

theorem step139831 : Forces 14 118 14 [1,3,0,6,8,12,0,9,10,13,11,5,2] [] Required := by
  refine priced 9996 [(556,p 0xa92730939441c834618830c2),(277,p 0x992730839439c834618830c2)] ?_
  decide +kernel

theorem step98838 : Forces 14 118 13 [1,3,0,6,8,12,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step139828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139830⟩, True.intro⟩, True.intro⟩, step139831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139832 : Forces 14 118 14 [1,3,0,6,8,0,12,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step139833 : Forces 14 118 14 [1,3,13,6,8,0,12,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step139834 : Forces 14 118 14 [1,3,0,6,8,13,12,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step139835 : Forces 14 118 14 [1,3,0,6,8,0,12,9,10,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step98839 : Forces 14 118 13 [1,3,0,6,8,0,12,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step139832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139833⟩, True.intro⟩, True.intro⟩, step139834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98840 : Forces 14 118 13 [1,3,0,6,8,0,0,9,10,12,11,5,2] [] Required := by
  refine priced 10 [(1,p 0x154c8314398834518828c2)] ?_
  decide +kernel

theorem step57737 : Forces 14 118 12 [1,3,0,6,8,0,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step98836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98837⟩, True.intro⟩, True.intro⟩, step98838⟩, step98839⟩, True.intro⟩, True.intro⟩, step98840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31487 : Forces 14 118 11 [1,3,0,6,8,0,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step57732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57733⟩, True.intro⟩, True.intro⟩, step57734⟩, step57735⟩, True.intro⟩, True.intro⟩, step57736⟩, step57737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57738 : Forces 14 118 12 [1,3,0,6,8,0,0,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step57739 : Forces 14 118 12 [1,3,11,6,8,0,0,9,0,10,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step57740 : Forces 14 118 12 [1,3,0,6,8,11,0,9,0,10,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad46cd4a0a92730839441c834618830c2),(416,p 0x366ad46cb4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step98841 : Forces 14 118 13 [1,3,0,6,8,0,11,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step98842 : Forces 14 118 13 [1,3,12,6,8,0,11,9,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step98843 : Forces 14 118 13 [1,3,0,6,8,12,11,9,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step98844 : Forces 14 118 13 [1,3,0,6,8,0,11,9,12,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step139836 : Forces 14 118 14 [1,3,0,6,8,0,11,9,0,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step139837 : Forces 14 118 14 [1,3,13,6,8,0,11,9,0,10,12,5,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step139838 : Forces 14 118 14 [1,3,0,6,8,13,11,9,0,10,12,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step139839 : Forces 14 118 14 [1,3,0,6,8,0,11,9,13,10,12,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step98845 : Forces 14 118 13 [1,3,0,6,8,0,11,9,0,10,12,5,2] [] Required := by
  refine splitGap ?_ step139836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139837⟩, True.intro⟩, True.intro⟩, step139838⟩, True.intro⟩, True.intro⟩, step139839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57741 : Forces 14 118 12 [1,3,0,6,8,0,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step98841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98842⟩, True.intro⟩, True.intro⟩, step98843⟩, True.intro⟩, True.intro⟩, step98844⟩, True.intro⟩, step98845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57742 : Forces 14 118 12 [1,3,0,6,8,0,0,9,11,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step57743 : Forces 14 118 12 [1,3,0,6,8,0,0,9,0,10,11,5,2] [] Required := by
  refine priced 9 [(1,p 0xd96941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step31488 : Forces 14 118 11 [1,3,0,6,8,0,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step57738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57739⟩, True.intro⟩, True.intro⟩, step57740⟩, step57741⟩, True.intro⟩, step57742⟩, True.intro⟩, step57743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57744 : Forces 14 118 12 [1,3,0,6,8,0,0,9,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step57745 : Forces 14 118 12 [1,3,11,6,8,0,0,9,0,0,10,5,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step98846 : Forces 14 118 13 [1,3,0,6,8,11,0,9,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step98847 : Forces 14 118 13 [1,3,12,6,8,11,0,9,0,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step139840 : Forces 14 118 14 [1,3,0,6,8,11,12,9,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step139841 : Forces 14 118 14 [1,3,13,6,8,11,12,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step181992 : Forces 14 118 17 [1,3,0,6,8,11,12,9,13,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181993 : Forces 14 118 17 [1,3,16,6,8,11,12,9,13,0,10,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step181994 : Forces 14 118 17 [1,3,0,6,8,11,12,9,13,16,10,5,2] [] Required := by
  refine collision 4 7 9 12 31 ?_
  decide +kernel

theorem step175805 : Forces 14 118 16 [1,3,0,6,8,11,12,9,13,0,10,5,2] [] Required := by
  refine splitGap ?_ step181992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165156 : Forces 14 118 15 [1,3,0,6,8,11,12,9,13,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step175805
  decide +kernel

theorem step139842 : Forces 14 118 14 [1,3,0,6,8,11,12,9,13,0,10,5,2] [] Required := by
  refine advance 3 5 ?_ step165156
  decide +kernel

theorem step139843 : Forces 14 118 14 [1,3,0,6,8,11,12,9,0,13,10,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step98848 : Forces 14 118 13 [1,3,0,6,8,11,12,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step139840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139842⟩, step139843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139844 : Forces 14 118 14 [1,3,0,6,8,11,0,9,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step139845 : Forces 14 118 14 [1,3,13,6,8,11,0,9,12,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step181995 : Forces 14 118 17 [1,3,0,6,8,11,13,9,12,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181996 : Forces 14 118 17 [1,3,16,6,8,11,13,9,12,0,10,5,2] [] Required := by
  refine collision 0 5 6 9 34 ?_
  decide +kernel

theorem step181997 : Forces 14 118 17 [1,3,0,6,8,11,13,9,12,16,10,5,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step175806 : Forces 14 118 16 [1,3,0,6,8,11,13,9,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step181995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165157 : Forces 14 118 15 [1,3,0,6,8,11,13,9,12,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step175806
  decide +kernel

theorem step139846 : Forces 14 118 14 [1,3,0,6,8,11,13,9,12,0,10,5,2] [] Required := by
  refine advance 3 5 ?_ step165157
  decide +kernel

theorem step139847 : Forces 14 118 14 [1,3,0,6,8,11,0,9,12,13,10,5,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step98849 : Forces 14 118 13 [1,3,0,6,8,11,0,9,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step139844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139846⟩, True.intro⟩, True.intro⟩, step139847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98850 : Forces 14 118 13 [1,3,0,6,8,11,0,9,0,12,10,5,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd4a0a92730839441c834618830c2),(667,p 0x64a4a0990730839439c82c518828c2),(1000,p 0x94a439ce)] ?_
  decide +kernel

theorem step57746 : Forces 14 118 12 [1,3,0,6,8,11,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step98846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98848⟩, True.intro⟩, step98849⟩, step98850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98851 : Forces 14 118 13 [1,3,0,6,8,0,11,9,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step98852 : Forces 14 118 13 [1,3,12,6,8,0,11,9,0,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step98853 : Forces 14 118 13 [1,3,0,6,8,12,11,9,0,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step139848 : Forces 14 118 14 [1,3,0,6,8,0,11,9,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step139849 : Forces 14 118 14 [1,3,13,6,8,0,11,9,12,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step139850 : Forces 14 118 14 [1,3,0,6,8,13,11,9,12,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step139851 : Forces 14 118 14 [1,3,0,6,8,0,11,9,12,13,10,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step98854 : Forces 14 118 13 [1,3,0,6,8,0,11,9,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step139848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139849⟩, True.intro⟩, True.intro⟩, step139850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98855 : Forces 14 118 13 [1,3,0,6,8,0,11,9,0,12,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x6ca4a04a4e44831439882c518828c2),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step57747 : Forces 14 118 12 [1,3,0,6,8,0,11,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step98851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98852⟩, True.intro⟩, True.intro⟩, step98853⟩, True.intro⟩, True.intro⟩, step98854⟩, step98855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98856 : Forces 14 118 13 [1,3,0,6,8,0,0,9,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step98857 : Forces 14 118 13 [1,3,12,6,8,0,0,9,11,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step98858 : Forces 14 118 13 [1,3,0,6,8,12,0,9,11,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step139852 : Forces 14 118 14 [1,3,0,6,8,0,12,9,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step139853 : Forces 14 118 14 [1,3,13,6,8,0,12,9,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step139854 : Forces 14 118 14 [1,3,0,6,8,13,12,9,11,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step139855 : Forces 14 118 14 [1,3,0,6,8,0,12,9,11,13,10,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step98859 : Forces 14 118 13 [1,3,0,6,8,0,12,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step139852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139853⟩, True.intro⟩, True.intro⟩, step139854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98860 : Forces 14 118 13 [1,3,0,6,8,0,0,9,11,12,10,5,2] [] Required := by
  refine priced 10 [(1,p 0x154c8314398834518828c2)] ?_
  decide +kernel

theorem step57748 : Forces 14 118 12 [1,3,0,6,8,0,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step98856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98857⟩, True.intro⟩, True.intro⟩, step98858⟩, step98859⟩, True.intro⟩, True.intro⟩, step98860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57749 : Forces 14 118 12 [1,3,0,6,8,0,0,9,0,11,10,5,2] [] Required := by
  refine priced 9 [(1,p 0xd96941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step31489 : Forces 14 118 11 [1,3,0,6,8,0,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step57744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57745⟩, True.intro⟩, True.intro⟩, step57746⟩, step57747⟩, True.intro⟩, step57748⟩, step57749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17260 : Forces 14 118 10 [1,3,0,6,8,0,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31484⟩, True.intro⟩, True.intro⟩, step31485⟩, step31486⟩, True.intro⟩, step31487⟩, step31488⟩, step31489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31490 : Forces 14 118 11 [1,3,0,6,8,0,0,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398834518828c2),(2,p 0xdb65292553447314318824418820c2),(2,p 0x1b294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step31491 : Forces 14 118 11 [1,3,10,6,8,0,0,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step31492 : Forces 14 118 11 [1,3,0,6,8,10,0,0,9,0,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0x6db354932a92730939441c834618830c2),(313,p 0x6db35492ea92730839439c834518828c2),(312,p 0x6db35492a992730839439c834518828c2),(313,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step57750 : Forces 14 118 12 [1,3,0,6,8,0,10,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step57751 : Forces 14 118 12 [1,3,11,6,8,0,10,0,9,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step57752 : Forces 14 118 12 [1,3,0,6,8,11,10,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa4952907128308414420834518828c2),(527,p 0x1b6cd524a928389418420a2c518828c2),(526,p 0xb5ac4210)] ?_
  decide +kernel

theorem step98861 : Forces 14 118 13 [1,3,0,6,8,0,10,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step98862 : Forces 14 118 13 [1,3,12,6,8,0,10,11,9,0,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step98863 : Forces 14 118 13 [1,3,0,6,8,12,10,11,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step98864 : Forces 14 118 13 [1,3,0,6,8,0,10,11,9,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step139856 : Forces 14 118 14 [1,3,0,6,8,0,10,11,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step139857 : Forces 14 118 14 [1,3,13,6,8,0,10,11,9,0,12,5,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step139858 : Forces 14 118 14 [1,3,0,6,8,13,10,11,9,0,12,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step139859 : Forces 14 118 14 [1,3,0,6,8,0,10,11,9,13,12,5,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step98865 : Forces 14 118 13 [1,3,0,6,8,0,10,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step139856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139857⟩, True.intro⟩, True.intro⟩, step139858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57753 : Forces 14 118 12 [1,3,0,6,8,0,10,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step98861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98862⟩, True.intro⟩, True.intro⟩, step98863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98864⟩, step98865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57754 : Forces 14 118 12 [1,3,0,6,8,0,10,0,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step98866 : Forces 14 118 13 [1,3,0,6,8,0,10,0,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step98867 : Forces 14 118 13 [1,3,12,6,8,0,10,0,9,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step98868 : Forces 14 118 13 [1,3,0,6,8,12,10,0,9,0,11,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step139860 : Forces 14 118 14 [1,3,0,6,8,0,10,12,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step139861 : Forces 14 118 14 [1,3,13,6,8,0,10,12,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step139862 : Forces 14 118 14 [1,3,0,6,8,13,10,12,9,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step139863 : Forces 14 118 14 [1,3,0,6,8,0,10,12,9,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step98869 : Forces 14 118 13 [1,3,0,6,8,0,10,12,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step139860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139861⟩, True.intro⟩, True.intro⟩, step139862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98870 : Forces 14 118 13 [1,3,0,6,8,0,10,0,9,12,11,5,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731431882c518828c2),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step57755 : Forces 14 118 12 [1,3,0,6,8,0,10,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step98866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98867⟩, True.intro⟩, True.intro⟩, step98868⟩, True.intro⟩, step98869⟩, True.intro⟩, step98870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31493 : Forces 14 118 11 [1,3,0,6,8,0,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step57750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57751⟩, True.intro⟩, True.intro⟩, step57752⟩, True.intro⟩, step57753⟩, True.intro⟩, step57754⟩, step57755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57756 : Forces 14 118 12 [1,3,0,6,8,0,0,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step57757 : Forces 14 118 12 [1,3,11,6,8,0,0,10,9,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step57758 : Forces 14 118 12 [1,3,0,6,8,11,0,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step98871 : Forces 14 118 13 [1,3,0,6,8,0,11,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step98872 : Forces 14 118 13 [1,3,12,6,8,0,11,10,9,0,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step98873 : Forces 14 118 13 [1,3,0,6,8,12,11,10,9,0,0,5,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520528e34618830c2),(416,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step98874 : Forces 14 118 13 [1,3,0,6,8,0,11,10,9,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step98875 : Forces 14 118 13 [1,3,0,6,8,0,11,10,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step57759 : Forces 14 118 12 [1,3,0,6,8,0,11,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step98871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98872⟩, True.intro⟩, True.intro⟩, step98873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98874⟩, step98875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57760 : Forces 14 118 12 [1,3,0,6,8,0,0,10,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step98876 : Forces 14 118 13 [1,3,0,6,8,0,0,10,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step98877 : Forces 14 118 13 [1,3,12,6,8,0,0,10,9,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step139864 : Forces 14 118 14 [1,3,0,6,8,12,0,10,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step139865 : Forces 14 118 14 [1,3,13,6,8,12,0,10,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step175807 : Forces 14 118 16 [1,3,0,6,8,12,13,10,9,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175808 : Forces 14 118 16 [1,3,15,6,8,12,13,10,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step175809 : Forces 14 118 16 [1,3,0,6,8,12,13,10,9,15,11,5,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step165158 : Forces 14 118 15 [1,3,0,6,8,12,13,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step175807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139866 : Forces 14 118 14 [1,3,0,6,8,12,13,10,9,0,11,5,2] [] Required := by
  refine advance 3 5 ?_ step165158
  decide +kernel

theorem step139867 : Forces 14 118 14 [1,3,0,6,8,12,0,10,9,13,11,5,2] [] Required := by
  refine priced 9996 [(556,p 0xa92730939441c834618830c2),(277,p 0x992730839439c834618830c2)] ?_
  decide +kernel

theorem step98878 : Forces 14 118 13 [1,3,0,6,8,12,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step139864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139866⟩, True.intro⟩, True.intro⟩, step139867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139868 : Forces 14 118 14 [1,3,0,6,8,0,12,10,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step139869 : Forces 14 118 14 [1,3,13,6,8,0,12,10,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step175810 : Forces 14 118 16 [1,3,0,6,8,13,12,10,9,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175811 : Forces 14 118 16 [1,3,15,6,8,13,12,10,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step175812 : Forces 14 118 16 [1,3,0,6,8,13,12,10,9,15,11,5,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step165159 : Forces 14 118 15 [1,3,0,6,8,13,12,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step175810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139870 : Forces 14 118 14 [1,3,0,6,8,13,12,10,9,0,11,5,2] [] Required := by
  refine advance 3 5 ?_ step165159
  decide +kernel

theorem step139871 : Forces 14 118 14 [1,3,0,6,8,0,12,10,9,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step98879 : Forces 14 118 13 [1,3,0,6,8,0,12,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step139868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139869⟩, True.intro⟩, True.intro⟩, step139870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98880 : Forces 14 118 13 [1,3,0,6,8,0,0,10,9,12,11,5,2] [] Required := by
  refine priced 10 [(1,p 0x154c8314398834518828c2)] ?_
  decide +kernel

theorem step57761 : Forces 14 118 12 [1,3,0,6,8,0,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step98876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98877⟩, True.intro⟩, True.intro⟩, step98878⟩, step98879⟩, True.intro⟩, True.intro⟩, step98880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31494 : Forces 14 118 11 [1,3,0,6,8,0,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step57756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57757⟩, True.intro⟩, True.intro⟩, step57758⟩, step57759⟩, True.intro⟩, True.intro⟩, step57760⟩, step57761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31495 : Forces 14 118 11 [1,3,0,6,8,0,0,0,9,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step57762 : Forces 14 118 12 [1,3,0,6,8,0,0,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d54c8314398834518828c2),(2,p 0x365292553447314318824418820c2),(2,p 0x294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step57763 : Forces 14 118 12 [1,3,11,6,8,0,0,0,9,0,10,5,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step98881 : Forces 14 118 13 [1,3,0,6,8,11,0,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step98882 : Forces 14 118 13 [1,3,12,6,8,11,0,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step98883 : Forces 14 118 13 [1,3,0,6,8,11,12,0,9,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c420c2c518828c2),(3,p 0x4210)] ?_
  decide +kernel

theorem step139872 : Forces 14 118 14 [1,3,0,6,8,11,0,12,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step139873 : Forces 14 118 14 [1,3,13,6,8,11,0,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step139874 : Forces 14 118 14 [1,3,0,6,8,11,13,12,9,0,10,5,2] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step139875 : Forces 14 118 14 [1,3,0,6,8,11,0,12,9,13,10,5,2] [] Required := by
  refine priced 9996 [(556,p 0xa92730939441c834618830c2),(277,p 0x992730839439c834618830c2)] ?_
  decide +kernel

theorem step98884 : Forces 14 118 13 [1,3,0,6,8,11,0,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step139872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139874⟩, True.intro⟩, True.intro⟩, step139875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98885 : Forces 14 118 13 [1,3,0,6,8,11,0,0,9,12,10,5,2] [] Required := by
  refine priced 10 [(1,p 0x2ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step57764 : Forces 14 118 12 [1,3,0,6,8,11,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step98881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98883⟩, step98884⟩, True.intro⟩, step98885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98886 : Forces 14 118 13 [1,3,0,6,8,0,11,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step98887 : Forces 14 118 13 [1,3,12,6,8,0,11,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step98888 : Forces 14 118 13 [1,3,0,6,8,12,11,0,9,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c420c2c518828c2),(3,p 0x4210)] ?_
  decide +kernel

theorem step139876 : Forces 14 118 14 [1,3,0,6,8,0,11,12,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step139877 : Forces 14 118 14 [1,3,13,6,8,0,11,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step139878 : Forces 14 118 14 [1,3,0,6,8,13,11,12,9,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step139879 : Forces 14 118 14 [1,3,0,6,8,0,11,12,9,13,10,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step98889 : Forces 14 118 13 [1,3,0,6,8,0,11,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step139876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139877⟩, True.intro⟩, True.intro⟩, step139878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98890 : Forces 14 118 13 [1,3,0,6,8,0,11,0,9,12,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731431882c518828c2),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step57765 : Forces 14 118 12 [1,3,0,6,8,0,11,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step98886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98887⟩, True.intro⟩, True.intro⟩, step98888⟩, True.intro⟩, step98889⟩, True.intro⟩, step98890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98891 : Forces 14 118 13 [1,3,0,6,8,0,0,11,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step98892 : Forces 14 118 13 [1,3,12,6,8,0,0,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step98893 : Forces 14 118 13 [1,3,0,6,8,12,0,11,9,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step139880 : Forces 14 118 14 [1,3,0,6,8,0,12,11,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step139881 : Forces 14 118 14 [1,3,13,6,8,0,12,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step181998 : Forces 14 118 17 [1,3,0,6,8,13,12,11,9,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181999 : Forces 14 118 17 [1,3,16,6,8,13,12,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step182000 : Forces 14 118 17 [1,3,0,6,8,13,12,11,9,16,10,5,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step175813 : Forces 14 118 16 [1,3,0,6,8,13,12,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step181998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165160 : Forces 14 118 15 [1,3,0,6,8,13,12,11,9,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step175813
  decide +kernel

theorem step139882 : Forces 14 118 14 [1,3,0,6,8,13,12,11,9,0,10,5,2] [] Required := by
  refine advance 3 5 ?_ step165160
  decide +kernel

theorem step139883 : Forces 14 118 14 [1,3,0,6,8,0,12,11,9,13,10,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step98894 : Forces 14 118 13 [1,3,0,6,8,0,12,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step139880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139881⟩, True.intro⟩, True.intro⟩, step139882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98895 : Forces 14 118 13 [1,3,0,6,8,0,0,11,9,12,10,5,2] [] Required := by
  refine priced 10000 [(175,p 0x154c8314418834518828c2),(351,p 0x154c8314398834518828c2),(176,p 0x134c731439882c518828c2),(351,p 0x13447314318824418820c2),(175,p 0x13446314318824418820c2),(176,p 0x1e318c)] ?_
  decide +kernel

theorem step57766 : Forces 14 118 12 [1,3,0,6,8,0,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step98891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98892⟩, True.intro⟩, True.intro⟩, step98893⟩, step98894⟩, True.intro⟩, True.intro⟩, step98895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57767 : Forces 14 118 12 [1,3,0,6,8,0,0,0,9,11,10,5,2] [] Required := by
  refine priced 10 [(1,p 0x5d54c8314398834518828c2)] ?_
  decide +kernel

theorem step31496 : Forces 14 118 11 [1,3,0,6,8,0,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step57762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57763⟩, True.intro⟩, True.intro⟩, step57764⟩, step57765⟩, step57766⟩, True.intro⟩, step57767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17261 : Forces 14 118 10 [1,3,0,6,8,0,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step31490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31491⟩, True.intro⟩, True.intro⟩, step31492⟩, step31493⟩, step31494⟩, True.intro⟩, step31495⟩, step31496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17262 : Forces 14 118 10 [1,3,0,6,8,0,0,0,0,9,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ab51b5d54c8314418834518828c2),(527,p 0xd9ab51b55344831439882c518828c2)] ?_
  decide +kernel

theorem step17263 : Forces 14 118 10 [1,3,0,6,8,0,0,0,0,0,9,5,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step17264 : Forces 14 118 10 [1,3,0,6,0,8,0,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e622394834518828c2),(2,p 0x1b6d555320e61e314824418820c2),(2,p 0x6d54d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step17265 : Forces 14 118 10 [1,3,9,6,0,8,0,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(1429,p 0x1b5d54d120e61a3148),(1428,p 0x195554cf1ce61a2948),(1429,p 0xbaa9a239ce)] ?_
  decide +kernel

theorem step17266 : Forces 14 118 10 [1,3,0,6,9,8,0,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0xdb6daea92730839441c834618830c2),(417,p 0xdaa9a239ce),(417,p 0xbaa9a239ce)] ?_
  decide +kernel

end Pure14L118
