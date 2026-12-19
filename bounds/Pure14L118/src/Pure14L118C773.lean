import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20330 : Forces 14 118 10 [1,7,0,4,0,0,0,6,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a9a2394834518828c2),(2,p 0x1b6d529282689e314824418820c2),(2,p 0x6d54c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step20331 : Forces 14 118 10 [1,7,9,4,0,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x36daa52504d13462902946),(3,p 0x36baa52504d13462902946),(3,p 0x36baa52504513462902946),(4,p 0x36baa52504512c52902946),(1,p 0x36ba64a5044d2c52902946)] ?_
  decide +kernel

theorem step20332 : Forces 14 118 10 [1,7,0,4,9,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(145,p 0xdb6d9a94154c8314418834618830c2),(565,p 0xdb6d9694154c8314418834518828c2),(64,p 0xdb6b94941344731439882c518828c2),(129,p 0xdb6b94941344731431882c518828c2),(65,p 0xdb6a94941344731431882c518828c2),(129,p 0x36aa64a5044631818c6),(32,p 0xdaa4a5244631818c6),(129,p 0xd5ac4a5244631818c6)] ?_
  decide +kernel

theorem step37719 : Forces 14 118 11 [1,7,0,4,0,9,0,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step37720 : Forces 14 118 11 [1,7,10,4,0,9,0,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(1000,p 0x1b6d529282641cc3c62902946),(333,p 0xdb6a94941120e61a3148),(667,p 0xdaaa92941120e61a3148)] ?_
  decide +kernel

theorem step37721 : Forces 14 118 11 [1,7,0,4,10,9,0,6,0,0,0,3,2] [] Required := by
  refine priced 10003 [(179,p 0x6db6cd4a0a92730939441c834618830c2),(357,p 0x6db6cb4a0a92730839441c834618830c2),(357,p 0x6db6ca4a0992730839441c834518828c2),(357,p 0x1b5494a439ce)] ?_
  decide +kernel

theorem step71075 : Forces 14 118 12 [1,7,0,4,0,9,10,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step71076 : Forces 14 118 12 [1,7,11,4,0,9,10,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step71077 : Forces 14 118 12 [1,7,0,4,11,9,10,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step117792 : Forces 14 118 13 [1,7,0,4,0,9,10,6,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117793 : Forces 14 118 13 [1,7,12,4,0,9,10,6,11,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step117794 : Forces 14 118 13 [1,7,0,4,12,9,10,6,11,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step117795 : Forces 14 118 13 [1,7,0,4,0,9,10,6,11,12,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad2316822414834518828c2),(1,p 0x1b316a1a314824418820c2)] ?_
  decide +kernel

theorem step117796 : Forces 14 118 13 [1,7,0,4,0,9,10,6,11,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step71078 : Forces 14 118 12 [1,7,0,4,0,9,10,6,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step117792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117793⟩, True.intro⟩, step117794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117795⟩, step117796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117797 : Forces 14 118 13 [1,7,0,4,0,9,10,6,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117798 : Forces 14 118 13 [1,7,12,4,0,9,10,6,0,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step117799 : Forces 14 118 13 [1,7,0,4,12,9,10,6,0,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step117800 : Forces 14 118 13 [1,7,0,4,0,9,10,6,12,11,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad2316822414834518828c2),(1,p 0x1b316a1a314824418820c2)] ?_
  decide +kernel

theorem step117801 : Forces 14 118 13 [1,7,0,4,0,9,10,6,0,11,12,3,2] [] Required := by
  refine priced 10002 [(294,p 0x6cd4a0524e292622414834518828c2),(588,p 0x2a525025271e394824418820c2),(589,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step71079 : Forces 14 118 12 [1,7,0,4,0,9,10,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step117797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117798⟩, True.intro⟩, step117799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117800⟩, True.intro⟩, step117801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71080 : Forces 14 118 12 [1,7,0,4,0,9,10,6,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step37722 : Forces 14 118 11 [1,7,0,4,0,9,10,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71076⟩, True.intro⟩, step71077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71078⟩, step71079⟩, step71080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71081 : Forces 14 118 12 [1,7,0,4,0,9,0,6,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step71082 : Forces 14 118 12 [1,7,11,4,0,9,0,6,10,0,0,3,2] [] Required := by
  refine priced 10003 [(93,p 0x36d9aa48b520a94731320a40e51862883142),(185,p 0xdb6529229482649cc3c62902946),(1111,p 0xdb6529229482641cc3462902946),(185,p 0xdae529229482641cc3462902946),(185,p 0x6d529492641cc3462902946)] ?_
  decide +kernel

theorem step71083 : Forces 14 118 12 [1,7,0,4,11,9,0,6,10,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step117802 : Forces 14 118 13 [1,7,0,4,0,9,11,6,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117803 : Forces 14 118 13 [1,7,12,4,0,9,11,6,10,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step117804 : Forces 14 118 13 [1,7,0,4,12,9,11,6,10,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step117805 : Forces 14 118 13 [1,7,0,4,0,9,11,6,10,12,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad2316822414834518828c2),(1,p 0x1b316a1a314824418820c2)] ?_
  decide +kernel

theorem step117806 : Forces 14 118 13 [1,7,0,4,0,9,11,6,10,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step71084 : Forces 14 118 12 [1,7,0,4,0,9,11,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step117802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117803⟩, True.intro⟩, step117804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117805⟩, step117806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71085 : Forces 14 118 12 [1,7,0,4,0,9,0,6,10,11,0,3,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e622414834618830c2),(527,p 0x1b356a16b49324e61a31482c418820c2)] ?_
  decide +kernel

theorem step71086 : Forces 14 118 12 [1,7,0,4,0,9,0,6,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step37723 : Forces 14 118 11 [1,7,0,4,0,9,0,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step71081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71082⟩, True.intro⟩, step71083⟩, True.intro⟩, step71084⟩, True.intro⟩, True.intro⟩, step71085⟩, step71086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37724 : Forces 14 118 11 [1,7,0,4,0,9,0,6,0,10,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step71087 : Forces 14 118 12 [1,7,0,4,0,9,0,6,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step71088 : Forces 14 118 12 [1,7,11,4,0,9,0,6,0,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step71089 : Forces 14 118 12 [1,7,0,4,11,9,0,6,0,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117807 : Forces 14 118 13 [1,7,0,4,0,9,11,6,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117808 : Forces 14 118 13 [1,7,12,4,0,9,11,6,0,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step117809 : Forces 14 118 13 [1,7,0,4,12,9,11,6,0,0,10,3,2] [] Required := by
  refine priced 10003 [(556,p 0x36d96940a49c4a4c34518828c2),(555,p 0x1b54a4a04a4e2c418820c2),(556,p 0x154c94a018c6)] ?_
  decide +kernel

theorem step169579 : Forces 14 118 15 [1,7,0,4,0,9,11,6,12,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169580 : Forces 14 118 15 [1,7,14,4,0,9,11,6,12,0,10,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step169581 : Forces 14 118 15 [1,7,0,4,14,9,11,6,12,0,10,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step169582 : Forces 14 118 15 [1,7,0,4,0,9,11,6,12,14,10,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step152543 : Forces 14 118 14 [1,7,0,4,0,9,11,6,12,0,10,3,2] [] Required := by
  refine splitGap ?_ step169579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169580⟩, True.intro⟩, step169581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117810 : Forces 14 118 13 [1,7,0,4,0,9,11,6,12,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152543
  decide +kernel

theorem step117811 : Forces 14 118 13 [1,7,0,4,0,9,11,6,0,12,10,3,2] [] Required := by
  refine priced 10002 [(294,p 0x6cd4a0524e292622414834518828c2),(588,p 0x2a525025271e394824418820c2),(589,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step71090 : Forces 14 118 12 [1,7,0,4,0,9,11,6,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step117807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117808⟩, True.intro⟩, step117809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117810⟩, step117811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117812 : Forces 14 118 13 [1,7,0,4,0,9,0,6,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117813 : Forces 14 118 13 [1,7,12,4,0,9,0,6,11,0,10,3,2] [] Required := by
  refine priced 40 [(1,p 0x365a9229482641cc3c62902946),(3,p 0x36529229482641cc3c62902946),(1,p 0x1b294914a41120e61a3148),(3,p 0xb94a49120e61a3148)] ?_
  decide +kernel

theorem step117814 : Forces 14 118 13 [1,7,0,4,12,9,0,6,11,0,10,3,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(185,p 0x1529492639cc24418820c2)] ?_
  decide +kernel

theorem step169583 : Forces 14 118 15 [1,7,0,4,0,9,12,6,11,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169584 : Forces 14 118 15 [1,7,14,4,0,9,12,6,11,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step169585 : Forces 14 118 15 [1,7,0,4,14,9,12,6,11,0,10,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step169586 : Forces 14 118 15 [1,7,0,4,0,9,12,6,11,14,10,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step152544 : Forces 14 118 14 [1,7,0,4,0,9,12,6,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step169583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169584⟩, True.intro⟩, step169585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117815 : Forces 14 118 13 [1,7,0,4,0,9,12,6,11,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152544
  decide +kernel

theorem step117816 : Forces 14 118 13 [1,7,0,4,0,9,0,6,11,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step71091 : Forces 14 118 12 [1,7,0,4,0,9,0,6,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step117812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117813⟩, True.intro⟩, step117814⟩, True.intro⟩, step117815⟩, True.intro⟩, True.intro⟩, step117816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71092 : Forces 14 118 12 [1,7,0,4,0,9,0,6,0,11,10,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9a941524e622414834518828c2),(1,p 0xa92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step37725 : Forces 14 118 11 [1,7,0,4,0,9,0,6,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step71087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71088⟩, True.intro⟩, step71089⟩, True.intro⟩, step71090⟩, True.intro⟩, step71091⟩, step71092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20333 : Forces 14 118 10 [1,7,0,4,0,9,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37720⟩, True.intro⟩, step37721⟩, True.intro⟩, step37722⟩, True.intro⟩, step37723⟩, step37724⟩, step37725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37726 : Forces 14 118 11 [1,7,0,4,0,0,9,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step37727 : Forces 14 118 11 [1,7,10,4,0,0,9,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db5494a04a4e44f18a40a51852882942),(1667,p 0xdaaa92940949c8962948)] ?_
  decide +kernel

theorem step37728 : Forces 14 118 11 [1,7,0,4,10,0,9,6,0,0,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x6db6cb4a0524e4c8314418834518828c2),(193,p 0x6db54a4a04a4e44731431882c518828c2),(192,p 0xdaa992940631820c6),(192,p 0x36a92948631818c6)] ?_
  decide +kernel

theorem step71093 : Forces 14 118 12 [1,7,0,4,0,10,9,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step71094 : Forces 14 118 12 [1,7,11,4,0,10,9,6,0,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step71095 : Forces 14 118 12 [1,7,0,4,11,10,9,6,0,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step117817 : Forces 14 118 13 [1,7,0,4,0,10,9,6,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117818 : Forces 14 118 13 [1,7,12,4,0,10,9,6,11,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step117819 : Forces 14 118 13 [1,7,0,4,12,10,9,6,11,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step117820 : Forces 14 118 13 [1,7,0,4,0,10,9,6,11,12,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad2316822414834518828c2),(1,p 0x1b316a1a314824418820c2)] ?_
  decide +kernel

theorem step117821 : Forces 14 118 13 [1,7,0,4,0,10,9,6,11,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step71096 : Forces 14 118 12 [1,7,0,4,0,10,9,6,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step117817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117818⟩, True.intro⟩, step117819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117820⟩, step117821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117822 : Forces 14 118 13 [1,7,0,4,0,10,9,6,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117823 : Forces 14 118 13 [1,7,12,4,0,10,9,6,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step117824 : Forces 14 118 13 [1,7,0,4,12,10,9,6,0,11,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step117825 : Forces 14 118 13 [1,7,0,4,0,10,9,6,12,11,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad2316822414834518828c2),(1,p 0x1b316a1a314824418820c2)] ?_
  decide +kernel

theorem step117826 : Forces 14 118 13 [1,7,0,4,0,10,9,6,0,11,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step71097 : Forces 14 118 12 [1,7,0,4,0,10,9,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step117822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117823⟩, True.intro⟩, step117824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117825⟩, True.intro⟩, step117826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117827 : Forces 14 118 13 [1,7,0,4,0,10,9,6,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117828 : Forces 14 118 13 [1,7,12,4,0,10,9,6,0,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117829 : Forces 14 118 13 [1,7,0,4,12,10,9,6,0,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152545 : Forces 14 118 14 [1,7,0,4,0,10,9,6,12,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152546 : Forces 14 118 14 [1,7,13,4,0,10,9,6,12,0,11,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step152547 : Forces 14 118 14 [1,7,0,4,13,10,9,6,12,0,11,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step152548 : Forces 14 118 14 [1,7,0,4,0,10,9,6,12,13,11,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step117830 : Forces 14 118 13 [1,7,0,4,0,10,9,6,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step152545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152546⟩, True.intro⟩, step152547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117831 : Forces 14 118 13 [1,7,0,4,0,10,9,6,0,12,11,3,2] [] Required := by
  refine priced 10002 [(294,p 0x6cd4a0524e292622414834518828c2),(588,p 0x2a525025271e394824418820c2),(589,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step71098 : Forces 14 118 12 [1,7,0,4,0,10,9,6,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step117827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117828⟩, True.intro⟩, step117829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117830⟩, step117831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37729 : Forces 14 118 11 [1,7,0,4,0,10,9,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71094⟩, True.intro⟩, step71095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71096⟩, step71097⟩, step71098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71099 : Forces 14 118 12 [1,7,0,4,0,0,9,6,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step71100 : Forces 14 118 12 [1,7,11,4,0,0,9,6,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step71101 : Forces 14 118 12 [1,7,0,4,11,0,9,6,10,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step117832 : Forces 14 118 13 [1,7,0,4,0,11,9,6,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117833 : Forces 14 118 13 [1,7,12,4,0,11,9,6,10,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step117834 : Forces 14 118 13 [1,7,0,4,12,11,9,6,10,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step117835 : Forces 14 118 13 [1,7,0,4,0,11,9,6,10,12,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad2316822414834518828c2),(1,p 0x1b316a1a314824418820c2)] ?_
  decide +kernel

theorem step117836 : Forces 14 118 13 [1,7,0,4,0,11,9,6,10,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step71102 : Forces 14 118 12 [1,7,0,4,0,11,9,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step117832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117833⟩, True.intro⟩, step117834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117835⟩, step117836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71103 : Forces 14 118 12 [1,7,0,4,0,0,9,6,10,11,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x1b356a1ab48d5a0aa2414834518828c2),(1,p 0x1b356a1ab48b5a0aa2414834518828c2),(2,p 0x6cd5a889a31482c418820c2)] ?_
  decide +kernel

theorem step71104 : Forces 14 118 12 [1,7,0,4,0,0,9,6,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step37730 : Forces 14 118 11 [1,7,0,4,0,0,9,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step71099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71100⟩, True.intro⟩, step71101⟩, step71102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71103⟩, step71104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37731 : Forces 14 118 11 [1,7,0,4,0,0,9,6,0,10,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a940a49caa2414834518828c2),(833,p 0x6cd5a8a94940949c89e31482c418820c2)] ?_
  decide +kernel

theorem step37732 : Forces 14 118 11 [1,7,0,4,0,0,9,6,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step20334 : Forces 14 118 10 [1,7,0,4,0,0,9,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37727⟩, True.intro⟩, step37728⟩, step37729⟩, True.intro⟩, True.intro⟩, step37730⟩, step37731⟩, step37732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37733 : Forces 14 118 11 [1,7,0,4,0,0,0,6,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step37734 : Forces 14 118 11 [1,7,10,4,0,0,0,6,9,0,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0x6db2d4914a41344d18a40c51852882942),(527,p 0x1b6ca52452904d13452902946),(526,p 0x1b54a52452904d13452902946),(526,p 0x1b54a52452904cf2c52902946)] ?_
  decide +kernel

theorem step37735 : Forces 14 118 11 [1,7,0,4,10,0,0,6,9,0,0,3,2] [] Required := by
  refine priced 9997 [(192,p 0x6db35491aa4154c9314418834618830c2),(513,p 0x6db354916a4154c8314418834518828c2),(64,p 0x6db354916a4154c8314398834518828c2),(128,p 0x6db294914a41344631431882c518828c2),(385,p 0x36529444631820c6)] ?_
  decide +kernel

theorem step71105 : Forces 14 118 12 [1,7,0,4,0,10,0,6,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step71106 : Forces 14 118 12 [1,7,11,4,0,10,0,6,9,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step71107 : Forces 14 118 12 [1,7,0,4,11,10,0,6,9,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step117837 : Forces 14 118 13 [1,7,0,4,0,10,11,6,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117838 : Forces 14 118 13 [1,7,12,4,0,10,11,6,9,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xdb6529229481e3148),(1,p 0x6d529491a3148)] ?_
  decide +kernel

theorem step117839 : Forces 14 118 13 [1,7,0,4,12,10,11,6,9,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step117840 : Forces 14 118 13 [1,7,0,4,0,10,11,6,9,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step117841 : Forces 14 118 13 [1,7,0,4,0,10,11,6,9,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step71108 : Forces 14 118 12 [1,7,0,4,0,10,11,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step117837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117838⟩, True.intro⟩, step117839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117840⟩, step117841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71109 : Forces 14 118 12 [1,7,0,4,0,10,0,6,9,11,0,3,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e622414834618830c2),(527,p 0x1b356a16b49324e61a31482c418820c2)] ?_
  decide +kernel

theorem step117842 : Forces 14 118 13 [1,7,0,4,0,10,0,6,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117843 : Forces 14 118 13 [1,7,12,4,0,10,0,6,9,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117844 : Forces 14 118 13 [1,7,0,4,12,10,0,6,9,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152549 : Forces 14 118 14 [1,7,0,4,0,10,12,6,9,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152550 : Forces 14 118 14 [1,7,13,4,0,10,12,6,9,0,11,3,2] [] Required := by
  refine priced 11 [(1,p 0x6cb52452903462902946),(2,p 0x2d4a1a2948)] ?_
  decide +kernel

theorem step152551 : Forces 14 118 14 [1,7,0,4,13,10,12,6,9,0,11,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step152552 : Forces 14 118 14 [1,7,0,4,0,10,12,6,9,13,11,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step117845 : Forces 14 118 13 [1,7,0,4,0,10,12,6,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step152549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152550⟩, True.intro⟩, step152551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117846 : Forces 14 118 13 [1,7,0,4,0,10,0,6,9,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step71110 : Forces 14 118 12 [1,7,0,4,0,10,0,6,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step117842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117843⟩, True.intro⟩, step117844⟩, True.intro⟩, step117845⟩, True.intro⟩, True.intro⟩, step117846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37736 : Forces 14 118 11 [1,7,0,4,0,10,0,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step71105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71106⟩, True.intro⟩, step71107⟩, True.intro⟩, step71108⟩, True.intro⟩, True.intro⟩, step71109⟩, step71110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71111 : Forces 14 118 12 [1,7,0,4,0,0,10,6,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step71112 : Forces 14 118 12 [1,7,11,4,0,0,10,6,9,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step71113 : Forces 14 118 12 [1,7,0,4,11,0,10,6,9,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step117847 : Forces 14 118 13 [1,7,0,4,0,11,10,6,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117848 : Forces 14 118 13 [1,7,12,4,0,11,10,6,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step117849 : Forces 14 118 13 [1,7,0,4,12,11,10,6,9,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step117850 : Forces 14 118 13 [1,7,0,4,0,11,10,6,9,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step117851 : Forces 14 118 13 [1,7,0,4,0,11,10,6,9,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step71114 : Forces 14 118 12 [1,7,0,4,0,11,10,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step117847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117848⟩, True.intro⟩, step117849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117850⟩, step117851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71115 : Forces 14 118 12 [1,7,0,4,0,0,10,6,9,11,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x1b356a1ab48d5a0aa2414834518828c2),(1,p 0x1b356a1ab48b5a0aa2414834518828c2),(2,p 0x6cd5a889a31482c418820c2)] ?_
  decide +kernel

theorem step71116 : Forces 14 118 12 [1,7,0,4,0,0,10,6,9,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step37737 : Forces 14 118 11 [1,7,0,4,0,0,10,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step71111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71112⟩, True.intro⟩, step71113⟩, step71114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71115⟩, step71116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37738 : Forces 14 118 11 [1,7,0,4,0,0,0,6,9,10,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a86ad231682aaa2394834518828c2),(370,p 0x1b316a2689a31482c418820c2)] ?_
  decide +kernel

theorem step37739 : Forces 14 118 11 [1,7,0,4,0,0,0,6,9,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step20335 : Forces 14 118 10 [1,7,0,4,0,0,0,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step37733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37734⟩, True.intro⟩, step37735⟩, step37736⟩, step37737⟩, True.intro⟩, True.intro⟩, step37738⟩, step37739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20336 : Forces 14 118 10 [1,7,0,4,0,0,0,6,0,9,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b35282aaa2414834518828c2),(833,p 0xd9ab51529282689e31482c418820c2)] ?_
  decide +kernel

theorem step37740 : Forces 14 118 11 [1,7,0,4,0,0,0,6,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step37741 : Forces 14 118 11 [1,7,10,4,0,0,0,6,0,0,9,3,2] [] Required := by
  refine collision 2 4 10 13 14 ?_
  decide +kernel

theorem step37742 : Forces 14 118 11 [1,7,0,4,10,0,0,6,0,0,9,3,2] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step71117 : Forces 14 118 12 [1,7,0,4,0,10,0,6,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step71118 : Forces 14 118 12 [1,7,11,4,0,10,0,6,0,0,9,3,2] [] Required := by
  refine priced 10001 [(833,p 0x36b94941320e61a3148),(834,p 0x36a92941320e61a3148),(1666,p 0x12948739c294a),(1667,p 0x294a)] ?_
  decide +kernel

theorem step71119 : Forces 14 118 12 [1,7,0,4,11,10,0,6,0,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b6cb4a0992730839441c834518828c2)] ?_
  decide +kernel

theorem step152553 : Forces 14 118 14 [1,7,0,4,0,10,11,6,0,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step152554 : Forces 14 118 14 [1,7,13,4,0,10,11,6,0,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step152555 : Forces 14 118 14 [1,7,0,4,13,10,11,6,0,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step178576 : Forces 14 118 16 [1,7,0,4,0,10,11,6,13,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178577 : Forces 14 118 16 [1,7,15,4,0,10,11,6,13,0,9,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step178578 : Forces 14 118 16 [1,7,0,4,15,10,11,6,13,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step178579 : Forces 14 118 16 [1,7,0,4,0,10,11,6,13,15,9,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step169587 : Forces 14 118 15 [1,7,0,4,0,10,11,6,13,0,9,3,2] [] Required := by
  refine splitGap ?_ step178576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178577⟩, True.intro⟩, step178578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152556 : Forces 14 118 14 [1,7,0,4,0,10,11,6,13,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169587
  decide +kernel

theorem step152557 : Forces 14 118 14 [1,7,0,4,0,10,11,6,0,13,9,3,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step117852 : Forces 14 118 13 [1,7,0,4,0,10,11,6,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step152553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152554⟩, True.intro⟩, step152555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152556⟩, step152557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71120 : Forces 14 118 12 [1,7,0,4,0,10,11,6,0,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117852
  decide +kernel

theorem step152558 : Forces 14 118 14 [1,7,0,4,0,10,0,6,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step152559 : Forces 14 118 14 [1,7,13,4,0,10,0,6,11,0,9,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step152560 : Forces 14 118 14 [1,7,0,4,13,10,0,6,11,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step178580 : Forces 14 118 16 [1,7,0,4,0,10,13,6,11,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178581 : Forces 14 118 16 [1,7,15,4,0,10,13,6,11,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step178582 : Forces 14 118 16 [1,7,0,4,15,10,13,6,11,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step178583 : Forces 14 118 16 [1,7,0,4,0,10,13,6,11,15,9,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step169588 : Forces 14 118 15 [1,7,0,4,0,10,13,6,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step178580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178581⟩, True.intro⟩, step178582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152561 : Forces 14 118 14 [1,7,0,4,0,10,13,6,11,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169588
  decide +kernel

theorem step152562 : Forces 14 118 14 [1,7,0,4,0,10,0,6,11,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step117853 : Forces 14 118 13 [1,7,0,4,0,10,0,6,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step152558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152559⟩, True.intro⟩, step152560⟩, True.intro⟩, step152561⟩, True.intro⟩, True.intro⟩, step152562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71121 : Forces 14 118 12 [1,7,0,4,0,10,0,6,11,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117853
  decide +kernel

theorem step71122 : Forces 14 118 12 [1,7,0,4,0,10,0,6,0,11,9,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9a941524e622414834518828c2),(1,p 0xa92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step37743 : Forces 14 118 11 [1,7,0,4,0,10,0,6,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step71117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71118⟩, True.intro⟩, step71119⟩, True.intro⟩, step71120⟩, True.intro⟩, step71121⟩, step71122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71123 : Forces 14 118 12 [1,7,0,4,0,0,10,6,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step71124 : Forces 14 118 12 [1,7,11,4,0,0,10,6,0,0,9,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x36a92940949c89a3148),(1428,p 0x174c94a06962948),(1429,p 0x25291a294a)] ?_
  decide +kernel

theorem step71125 : Forces 14 118 12 [1,7,0,4,11,0,10,6,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step152563 : Forces 14 118 14 [1,7,0,4,0,11,10,6,0,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step152564 : Forces 14 118 14 [1,7,13,4,0,11,10,6,0,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step152565 : Forces 14 118 14 [1,7,0,4,13,11,10,6,0,0,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5494a04a4e24418820c2),(1666,p 0x2a4a52),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step178584 : Forces 14 118 16 [1,7,0,4,0,11,10,6,13,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178585 : Forces 14 118 16 [1,7,15,4,0,11,10,6,13,0,9,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step178586 : Forces 14 118 16 [1,7,0,4,15,11,10,6,13,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step178587 : Forces 14 118 16 [1,7,0,4,0,11,10,6,13,15,9,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step169589 : Forces 14 118 15 [1,7,0,4,0,11,10,6,13,0,9,3,2] [] Required := by
  refine splitGap ?_ step178584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178585⟩, True.intro⟩, step178586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152566 : Forces 14 118 14 [1,7,0,4,0,11,10,6,13,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169589
  decide +kernel

theorem step152567 : Forces 14 118 14 [1,7,0,4,0,11,10,6,0,13,9,3,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step117854 : Forces 14 118 13 [1,7,0,4,0,11,10,6,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step152563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152564⟩, True.intro⟩, step152565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152566⟩, step152567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71126 : Forces 14 118 12 [1,7,0,4,0,11,10,6,0,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117854
  decide +kernel

theorem step71127 : Forces 14 118 12 [1,7,0,4,0,0,10,6,11,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x529434529418c6)] ?_
  decide +kernel

theorem step71128 : Forces 14 118 12 [1,7,0,4,0,0,10,6,0,11,9,3,2] [] Required := by
  refine priced 9997 [(333,p 0xd9a940a49c9a2414834518828c2),(667,p 0xb94940949c89e31482c418820c2),(333,p 0xa94940949c89e314824418820c2),(334,p 0x1a294a)] ?_
  decide +kernel

theorem step37744 : Forces 14 118 11 [1,7,0,4,0,0,10,6,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step71123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71124⟩, True.intro⟩, step71125⟩, step71126⟩, True.intro⟩, True.intro⟩, step71127⟩, step71128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71129 : Forces 14 118 12 [1,7,0,4,0,0,0,6,10,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step71130 : Forces 14 118 12 [1,7,11,4,0,0,0,6,10,0,9,3,2] [] Required := by
  refine priced 10001 [(1429,p 0x1729492279a2948),(1428,p 0x172949226962948),(1429,p 0xa52889a294a)] ?_
  decide +kernel

theorem step71131 : Forces 14 118 12 [1,7,0,4,11,0,0,6,10,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x52943c631818c6)] ?_
  decide +kernel

theorem step152568 : Forces 14 118 14 [1,7,0,4,0,11,0,6,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step152569 : Forces 14 118 14 [1,7,13,4,0,11,0,6,10,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x365a9229482641cc3462902946),(2,p 0x16a5111ce61a2948)] ?_
  decide +kernel

theorem step152570 : Forces 14 118 14 [1,7,0,4,13,11,0,6,10,0,9,3,2] [] Required := by
  refine priced 9998 [(714,p 0xd9aa48d520a92730839441c834618830c2),(715,p 0x14a50839c18c6),(714,p 0x739c18c6)] ?_
  decide +kernel

theorem step178588 : Forces 14 118 16 [1,7,0,4,0,11,13,6,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178589 : Forces 14 118 16 [1,7,15,4,0,11,13,6,10,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step178590 : Forces 14 118 16 [1,7,0,4,15,11,13,6,10,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step178591 : Forces 14 118 16 [1,7,0,4,0,11,13,6,10,15,9,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step169590 : Forces 14 118 15 [1,7,0,4,0,11,13,6,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step178588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178589⟩, True.intro⟩, step178590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152571 : Forces 14 118 14 [1,7,0,4,0,11,13,6,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169590
  decide +kernel

theorem step152572 : Forces 14 118 14 [1,7,0,4,0,11,0,6,10,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step117855 : Forces 14 118 13 [1,7,0,4,0,11,0,6,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step152568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152569⟩, True.intro⟩, step152570⟩, True.intro⟩, step152571⟩, True.intro⟩, True.intro⟩, step152572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71132 : Forces 14 118 12 [1,7,0,4,0,11,0,6,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step117855
  decide +kernel

theorem step71133 : Forces 14 118 12 [1,7,0,4,0,0,11,6,10,0,9,3,2] [] Required := by
  refine priced 9998 [(476,p 0x1b35491aa40a51c9a239482c518828c2),(238,p 0xd96a48a52089a314824418820c2),(2143,p 0x14a50d2c529020c6),(2381,p 0x318c)] ?_
  decide +kernel

theorem step71134 : Forces 14 118 12 [1,7,0,4,0,0,0,6,10,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step37745 : Forces 14 118 11 [1,7,0,4,0,0,0,6,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step71129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71130⟩, True.intro⟩, step71131⟩, step71132⟩, step71133⟩, True.intro⟩, True.intro⟩, step71134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37746 : Forces 14 118 11 [1,7,0,4,0,0,0,6,0,10,9,3,2] [] Required := by
  refine priced 10000 [(526,p 0x1b35282a9a2414834518828c2),(790,p 0x1529282289a314824418820c2),(263,p 0x79a294a),(263,p 0x739c294a)] ?_
  decide +kernel

theorem step20337 : Forces 14 118 10 [1,7,0,4,0,0,0,6,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step37740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37741⟩, True.intro⟩, step37742⟩, step37743⟩, step37744⟩, True.intro⟩, step37745⟩, step37746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10802 : Forces 14 118 9 [1,7,0,4,0,0,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20331⟩, True.intro⟩, step20332⟩, step20333⟩, step20334⟩, True.intro⟩, step20335⟩, step20336⟩, step20337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4619 : Forces 14 118 8 [1,7,0,4,0,0,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step10802
  decide +kernel

theorem step4620 : Forces 14 118 8 [1,0,7,4,0,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 9998 [(318,p 0x1b6db35282aaa641481ca31a3082),(19,p 0x1b6d529282689a314818a3162882),(805,p 0x1b6d529282689a314814a3122082),(94,p 0x1b55529282689a294814a3122082),(37,p 0x36aa64a5044f18a50e1882),(281,p 0x36aa64a5044d14a50e1882)] ?_
  decide +kernel

theorem step4621 : Forces 14 118 8 [1,0,0,4,7,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(159,p 0x1b6db35282e992628931079a3082),(158,p 0x1b6db2d282a99062883106962882),(318,p 0x1b6db2d282a89062883106962882),(159,p 0x1b6db2d282a89062873106962882),(158,p 0x1b6d525282688e62863105962882),(159,p 0x356b264a5044631838a1082)] ?_
  decide +kernel

end Pure14L118
