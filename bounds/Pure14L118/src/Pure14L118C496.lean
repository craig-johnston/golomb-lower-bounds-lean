import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32701 : Forces 14 118 11 [1,3,0,0,9,0,0,6,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step32702 : Forces 14 118 11 [1,3,10,0,9,0,0,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step61914 : Forces 14 118 12 [1,3,0,10,9,0,0,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step61915 : Forces 14 118 12 [1,3,11,10,9,0,0,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step107295 : Forces 14 118 13 [1,3,0,10,9,11,0,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step107296 : Forces 14 118 13 [1,3,12,10,9,11,0,6,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step146791 : Forces 14 118 14 [1,3,0,10,9,11,12,6,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146792 : Forces 14 118 14 [1,3,13,10,9,11,12,6,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step146793 : Forces 14 118 14 [1,3,0,10,9,11,12,6,8,13,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146794 : Forces 14 118 14 [1,3,0,10,9,11,12,6,8,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step107297 : Forces 14 118 13 [1,3,0,10,9,11,12,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step146791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146793⟩, step146794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107298 : Forces 14 118 13 [1,3,0,10,9,11,0,6,8,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step107299 : Forces 14 118 13 [1,3,0,10,9,11,0,6,8,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61916 : Forces 14 118 12 [1,3,0,10,9,11,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107297⟩, True.intro⟩, True.intro⟩, step107298⟩, step107299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107300 : Forces 14 118 13 [1,3,0,10,9,0,11,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step107301 : Forces 14 118 13 [1,3,12,10,9,0,11,6,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step146795 : Forces 14 118 14 [1,3,0,10,9,12,11,6,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146796 : Forces 14 118 14 [1,3,13,10,9,12,11,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step146797 : Forces 14 118 14 [1,3,0,10,9,12,11,6,8,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step176836 : Forces 14 118 16 [1,3,0,10,9,12,11,6,8,0,13,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176837 : Forces 14 118 16 [1,3,15,10,9,12,11,6,8,0,13,5,2] [] Required := by
  refine collision 1 3 10 12 18 ?_
  decide +kernel

theorem step176838 : Forces 14 118 16 [1,3,0,10,9,12,11,6,8,15,13,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step166680 : Forces 14 118 15 [1,3,0,10,9,12,11,6,8,0,13,5,2] [] Required := by
  refine splitGap ?_ step176836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146798 : Forces 14 118 14 [1,3,0,10,9,12,11,6,8,0,13,5,2] [] Required := by
  refine advance 7 9 ?_ step166680
  decide +kernel

theorem step107302 : Forces 14 118 13 [1,3,0,10,9,12,11,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step146795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146797⟩, step146798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146799 : Forces 14 118 14 [1,3,0,10,9,0,11,6,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146800 : Forces 14 118 14 [1,3,13,10,9,0,11,6,8,12,0,5,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step146801 : Forces 14 118 14 [1,3,0,10,9,13,11,6,8,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146802 : Forces 14 118 14 [1,3,0,10,9,0,11,6,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107303 : Forces 14 118 13 [1,3,0,10,9,0,11,6,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step146799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146800⟩, True.intro⟩, True.intro⟩, step146801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107304 : Forces 14 118 13 [1,3,0,10,9,0,11,6,8,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61917 : Forces 14 118 12 [1,3,0,10,9,0,11,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107301⟩, True.intro⟩, True.intro⟩, step107302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107303⟩, step107304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61918 : Forces 14 118 12 [1,3,0,10,9,0,0,6,8,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step107305 : Forces 14 118 13 [1,3,0,10,9,0,0,6,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step107306 : Forces 14 118 13 [1,3,12,10,9,0,0,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step146803 : Forces 14 118 14 [1,3,0,10,9,12,0,6,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146804 : Forces 14 118 14 [1,3,13,10,9,12,0,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step146805 : Forces 14 118 14 [1,3,0,10,9,12,13,6,8,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step146806 : Forces 14 118 14 [1,3,0,10,9,12,0,6,8,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step107307 : Forces 14 118 13 [1,3,0,10,9,12,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step146803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146805⟩, True.intro⟩, True.intro⟩, step146806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107308 : Forces 14 118 13 [1,3,0,10,9,0,12,6,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step107309 : Forces 14 118 13 [1,3,0,10,9,0,0,6,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step61919 : Forces 14 118 12 [1,3,0,10,9,0,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step107305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107306⟩, True.intro⟩, True.intro⟩, step107307⟩, step107308⟩, True.intro⟩, True.intro⟩, step107309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32703 : Forces 14 118 11 [1,3,0,10,9,0,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step61914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61915⟩, True.intro⟩, True.intro⟩, step61916⟩, step61917⟩, True.intro⟩, True.intro⟩, step61918⟩, step61919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61920 : Forces 14 118 12 [1,3,0,0,9,10,0,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step61921 : Forces 14 118 12 [1,3,11,0,9,10,0,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step107310 : Forces 14 118 13 [1,3,0,11,9,10,0,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146807 : Forces 14 118 14 [1,3,12,11,9,10,0,6,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step146808 : Forces 14 118 14 [1,3,12,11,9,10,13,6,8,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step146809 : Forces 14 118 14 [1,3,12,11,9,10,0,6,8,13,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step146810 : Forces 14 118 14 [1,3,12,11,9,10,0,6,8,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step107311 : Forces 14 118 13 [1,3,12,11,9,10,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step146807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146808⟩, True.intro⟩, True.intro⟩, step146809⟩, step146810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146811 : Forces 14 118 14 [1,3,0,11,9,10,12,6,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146812 : Forces 14 118 14 [1,3,13,11,9,10,12,6,8,0,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step146813 : Forces 14 118 14 [1,3,0,11,9,10,12,6,8,13,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146814 : Forces 14 118 14 [1,3,0,11,9,10,12,6,8,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step107312 : Forces 14 118 13 [1,3,0,11,9,10,12,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step146811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146813⟩, step146814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107313 : Forces 14 118 13 [1,3,0,11,9,10,0,6,8,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step107314 : Forces 14 118 13 [1,3,0,11,9,10,0,6,8,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61922 : Forces 14 118 12 [1,3,0,11,9,10,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107312⟩, True.intro⟩, True.intro⟩, step107313⟩, step107314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107315 : Forces 14 118 13 [1,3,0,0,9,10,11,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step107316 : Forces 14 118 13 [1,3,12,0,9,10,11,6,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step107317 : Forces 14 118 13 [1,3,0,12,9,10,11,6,8,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step107318 : Forces 14 118 13 [1,3,0,0,9,10,11,6,8,12,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x6cd5a86ad2356816b39134618830c2),(333,p 0x1ab5891c318818c2),(333,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step107319 : Forces 14 118 13 [1,3,0,0,9,10,11,6,8,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61923 : Forces 14 118 12 [1,3,0,0,9,10,11,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107316⟩, step107317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107318⟩, step107319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61924 : Forces 14 118 12 [1,3,0,0,9,10,0,6,8,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step107320 : Forces 14 118 13 [1,3,0,0,9,10,0,6,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step107321 : Forces 14 118 13 [1,3,12,0,9,10,0,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step146815 : Forces 14 118 14 [1,3,0,12,9,10,0,6,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146816 : Forces 14 118 14 [1,3,13,12,9,10,0,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step146817 : Forces 14 118 14 [1,3,0,12,9,10,13,6,8,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step146818 : Forces 14 118 14 [1,3,0,12,9,10,0,6,8,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step107322 : Forces 14 118 13 [1,3,0,12,9,10,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step146815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146817⟩, True.intro⟩, True.intro⟩, step146818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107323 : Forces 14 118 13 [1,3,0,0,9,10,12,6,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step107324 : Forces 14 118 13 [1,3,0,0,9,10,0,6,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step61925 : Forces 14 118 12 [1,3,0,0,9,10,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step107320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107321⟩, step107322⟩, True.intro⟩, True.intro⟩, step107323⟩, True.intro⟩, True.intro⟩, step107324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32704 : Forces 14 118 11 [1,3,0,0,9,10,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step61920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61921⟩, step61922⟩, True.intro⟩, True.intro⟩, step61923⟩, True.intro⟩, True.intro⟩, step61924⟩, step61925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61926 : Forces 14 118 12 [1,3,0,0,9,0,10,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step61927 : Forces 14 118 12 [1,3,11,0,9,0,10,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step107325 : Forces 14 118 13 [1,3,0,11,9,0,10,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step107326 : Forces 14 118 13 [1,3,12,11,9,0,10,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step146819 : Forces 14 118 14 [1,3,0,11,9,12,10,6,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146820 : Forces 14 118 14 [1,3,13,11,9,12,10,6,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step146821 : Forces 14 118 14 [1,3,0,11,9,12,10,6,8,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step146822 : Forces 14 118 14 [1,3,0,11,9,12,10,6,8,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step107327 : Forces 14 118 13 [1,3,0,11,9,12,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step146819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146821⟩, step146822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107328 : Forces 14 118 13 [1,3,0,11,9,0,10,6,8,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step146823 : Forces 14 118 14 [1,3,0,11,9,0,10,6,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step146824 : Forces 14 118 14 [1,3,13,11,9,0,10,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step176839 : Forces 14 118 16 [1,3,0,11,9,13,10,6,8,0,12,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176840 : Forces 14 118 16 [1,3,15,11,9,13,10,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step176841 : Forces 14 118 16 [1,3,0,11,9,13,10,6,8,15,12,5,2] [] Required := by
  refine collision 4 7 9 12 32 ?_
  decide +kernel

theorem step166681 : Forces 14 118 15 [1,3,0,11,9,13,10,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step176839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146825 : Forces 14 118 14 [1,3,0,11,9,13,10,6,8,0,12,5,2] [] Required := by
  refine advance 7 9 ?_ step166681
  decide +kernel

theorem step146826 : Forces 14 118 14 [1,3,0,11,9,0,10,6,8,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step107329 : Forces 14 118 13 [1,3,0,11,9,0,10,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step146823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146824⟩, True.intro⟩, True.intro⟩, step146825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61928 : Forces 14 118 12 [1,3,0,11,9,0,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107326⟩, True.intro⟩, True.intro⟩, step107327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107328⟩, step107329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107330 : Forces 14 118 13 [1,3,0,0,9,11,10,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step107331 : Forces 14 118 13 [1,3,12,0,9,11,10,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step107332 : Forces 14 118 13 [1,3,0,12,9,11,10,6,8,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step107333 : Forces 14 118 13 [1,3,0,0,9,11,10,6,8,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step146827 : Forces 14 118 14 [1,3,0,0,9,11,10,6,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step146828 : Forces 14 118 14 [1,3,13,0,9,11,10,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step176842 : Forces 14 118 16 [1,3,0,13,9,11,10,6,8,0,12,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176843 : Forces 14 118 16 [1,3,15,13,9,11,10,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step176844 : Forces 14 118 16 [1,3,0,13,9,11,10,6,8,15,12,5,2] [] Required := by
  refine collision 5 8 9 11 27 ?_
  decide +kernel

theorem step166682 : Forces 14 118 15 [1,3,0,13,9,11,10,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step176842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146829 : Forces 14 118 14 [1,3,0,13,9,11,10,6,8,0,12,5,2] [] Required := by
  refine advance 7 9 ?_ step166682
  decide +kernel

theorem step146830 : Forces 14 118 14 [1,3,0,0,9,11,10,6,8,13,12,5,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step107334 : Forces 14 118 13 [1,3,0,0,9,11,10,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step146827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146828⟩, step146829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61929 : Forces 14 118 12 [1,3,0,0,9,11,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107331⟩, step107332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107333⟩, step107334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107335 : Forces 14 118 13 [1,3,0,0,9,0,10,6,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step107336 : Forces 14 118 13 [1,3,12,0,9,0,10,6,8,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step146831 : Forces 14 118 14 [1,3,0,12,9,0,10,6,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146832 : Forces 14 118 14 [1,3,13,12,9,0,10,6,8,11,0,5,2] [] Required := by
  refine collision 2 4 7 10 25 ?_
  decide +kernel

theorem step146833 : Forces 14 118 14 [1,3,0,12,9,13,10,6,8,11,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146834 : Forces 14 118 14 [1,3,0,12,9,0,10,6,8,11,13,5,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step107337 : Forces 14 118 13 [1,3,0,12,9,0,10,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step146831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146832⟩, True.intro⟩, True.intro⟩, step146833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107338 : Forces 14 118 13 [1,3,0,0,9,12,10,6,8,11,0,5,2] [] Required := by
  refine priced 38 [(2,p 0x6cd5a86ad2356816b39134618830c2),(1,p 0x366ad435691ab40f2c518828c2)] ?_
  decide +kernel

theorem step107339 : Forces 14 118 13 [1,3,0,0,9,0,10,6,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61930 : Forces 14 118 12 [1,3,0,0,9,0,10,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step107335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107336⟩, step107337⟩, True.intro⟩, step107338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61931 : Forces 14 118 12 [1,3,0,0,9,0,10,6,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32705 : Forces 14 118 11 [1,3,0,0,9,0,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step61926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61927⟩, step61928⟩, True.intro⟩, step61929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61930⟩, step61931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61932 : Forces 14 118 12 [1,3,0,0,9,0,0,6,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x1b356a2688e628d24418820c2),(2,p 0x356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step61933 : Forces 14 118 12 [1,3,11,0,9,0,0,6,8,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step61934 : Forces 14 118 12 [1,3,0,11,9,0,0,6,8,10,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x366ad435691ab415549314418834618830c2),(445,p 0x366ad4356916b4154c831431882c518828c2),(111,p 0x1b356a16b4954c731431882c518828c2),(111,p 0x1b356a16b49544731431882c518828c2)] ?_
  decide +kernel

theorem step61935 : Forces 14 118 12 [1,3,0,0,9,11,0,6,8,10,0,5,2] [] Required := by
  refine priced 49 [(3,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x366ad435691ab41528e612728d2c518828c2),(1,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step107340 : Forces 14 118 13 [1,3,0,0,9,0,11,6,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step107341 : Forces 14 118 13 [1,3,12,0,9,0,11,6,8,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5863182108)] ?_
  decide +kernel

theorem step107342 : Forces 14 118 13 [1,3,0,12,9,0,11,6,8,10,0,5,2] [] Required := by
  refine priced 10002 [(256,p 0xd9ab50d5a46ad0549314418834618830c2),(513,p 0xd9ab50d5a45ad04c831431882c518828c2),(257,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step107343 : Forces 14 118 13 [1,3,0,0,9,12,11,6,8,10,0,5,2] [] Required := by
  refine priced 38 [(2,p 0x6cd5a86ad2356816b39134618830c2),(1,p 0x366ad435691ab40f2c518828c2)] ?_
  decide +kernel

theorem step107344 : Forces 14 118 13 [1,3,0,0,9,0,11,6,8,10,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61936 : Forces 14 118 12 [1,3,0,0,9,0,11,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step107340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107341⟩, step107342⟩, True.intro⟩, step107343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61937 : Forces 14 118 12 [1,3,0,0,9,0,0,6,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32706 : Forces 14 118 11 [1,3,0,0,9,0,0,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step61932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61933⟩, step61934⟩, True.intro⟩, step61935⟩, step61936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61938 : Forces 14 118 12 [1,3,0,0,9,0,0,6,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step61939 : Forces 14 118 12 [1,3,11,0,9,0,0,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step107345 : Forces 14 118 13 [1,3,0,11,9,0,0,6,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step107346 : Forces 14 118 13 [1,3,12,11,9,0,0,6,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step146835 : Forces 14 118 14 [1,3,0,11,9,12,0,6,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146836 : Forces 14 118 14 [1,3,13,11,9,12,0,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182692 : Forces 14 118 17 [1,3,0,11,9,12,13,6,8,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182693 : Forces 14 118 17 [1,3,16,11,9,12,13,6,8,0,10,5,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step182694 : Forces 14 118 17 [1,3,0,11,9,12,13,6,8,16,10,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step176845 : Forces 14 118 16 [1,3,0,11,9,12,13,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step182692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166683 : Forces 14 118 15 [1,3,0,11,9,12,13,6,8,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176845
  decide +kernel

theorem step146837 : Forces 14 118 14 [1,3,0,11,9,12,13,6,8,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step166683
  decide +kernel

theorem step146838 : Forces 14 118 14 [1,3,0,11,9,12,0,6,8,13,10,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step107347 : Forces 14 118 13 [1,3,0,11,9,12,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step146835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146837⟩, True.intro⟩, True.intro⟩, step146838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146839 : Forces 14 118 14 [1,3,0,11,9,0,12,6,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step146840 : Forces 14 118 14 [1,3,13,11,9,0,12,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182695 : Forces 14 118 17 [1,3,0,11,9,13,12,6,8,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182696 : Forces 14 118 17 [1,3,16,11,9,13,12,6,8,0,10,5,2] [] Required := by
  refine collision 1 5 5 9 39 ?_
  decide +kernel

theorem step182697 : Forces 14 118 17 [1,3,0,11,9,13,12,6,8,16,10,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step176846 : Forces 14 118 16 [1,3,0,11,9,13,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step182695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166684 : Forces 14 118 15 [1,3,0,11,9,13,12,6,8,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176846
  decide +kernel

theorem step146841 : Forces 14 118 14 [1,3,0,11,9,13,12,6,8,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step166684
  decide +kernel

theorem step146842 : Forces 14 118 14 [1,3,0,11,9,0,12,6,8,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step107348 : Forces 14 118 13 [1,3,0,11,9,0,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step146839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146840⟩, True.intro⟩, True.intro⟩, step146841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107349 : Forces 14 118 13 [1,3,0,11,9,0,0,6,8,12,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step61940 : Forces 14 118 12 [1,3,0,11,9,0,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step107345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107346⟩, True.intro⟩, True.intro⟩, step107347⟩, step107348⟩, True.intro⟩, True.intro⟩, step107349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107350 : Forces 14 118 13 [1,3,0,0,9,11,0,6,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step107351 : Forces 14 118 13 [1,3,12,0,9,11,0,6,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step146843 : Forces 14 118 14 [1,3,0,12,9,11,0,6,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146844 : Forces 14 118 14 [1,3,13,12,9,11,0,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182698 : Forces 14 118 17 [1,3,0,12,9,11,13,6,8,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182699 : Forces 14 118 17 [1,3,16,12,9,11,13,6,8,0,10,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step182700 : Forces 14 118 17 [1,3,0,12,9,11,13,6,8,16,10,5,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step176847 : Forces 14 118 16 [1,3,0,12,9,11,13,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step182698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166685 : Forces 14 118 15 [1,3,0,12,9,11,13,6,8,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176847
  decide +kernel

theorem step146845 : Forces 14 118 14 [1,3,0,12,9,11,13,6,8,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step166685
  decide +kernel

theorem step146846 : Forces 14 118 14 [1,3,0,12,9,11,0,6,8,13,10,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step107352 : Forces 14 118 13 [1,3,0,12,9,11,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step146843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146845⟩, True.intro⟩, True.intro⟩, step146846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146847 : Forces 14 118 14 [1,3,0,0,9,11,12,6,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step146848 : Forces 14 118 14 [1,3,13,0,9,11,12,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182701 : Forces 14 118 17 [1,3,0,13,9,11,12,6,8,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182702 : Forces 14 118 17 [1,3,16,13,9,11,12,6,8,0,10,5,2] [] Required := by
  refine collision 2 4 5 8 29 ?_
  decide +kernel

theorem step182703 : Forces 14 118 17 [1,3,0,13,9,11,12,6,8,16,10,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step176848 : Forces 14 118 16 [1,3,0,13,9,11,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step182701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166686 : Forces 14 118 15 [1,3,0,13,9,11,12,6,8,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176848
  decide +kernel

theorem step146849 : Forces 14 118 14 [1,3,0,13,9,11,12,6,8,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step166686
  decide +kernel

theorem step146850 : Forces 14 118 14 [1,3,0,0,9,11,12,6,8,13,10,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step107353 : Forces 14 118 13 [1,3,0,0,9,11,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step146847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146848⟩, step146849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107354 : Forces 14 118 13 [1,3,0,0,9,11,0,6,8,12,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step61941 : Forces 14 118 12 [1,3,0,0,9,11,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step107350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107351⟩, step107352⟩, True.intro⟩, True.intro⟩, step107353⟩, True.intro⟩, True.intro⟩, step107354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61942 : Forces 14 118 12 [1,3,0,0,9,0,11,6,8,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step61943 : Forces 14 118 12 [1,3,0,0,9,0,0,6,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step32707 : Forces 14 118 11 [1,3,0,0,9,0,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step61938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61939⟩, step61940⟩, True.intro⟩, step61941⟩, step61942⟩, True.intro⟩, True.intro⟩, step61943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17515 : Forces 14 118 10 [1,3,0,0,9,0,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step32701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32702⟩, step32703⟩, True.intro⟩, step32704⟩, step32705⟩, True.intro⟩, True.intro⟩, step32706⟩, step32707⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
