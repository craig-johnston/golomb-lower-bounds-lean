import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25848 : Forces 14 118 11 [1,6,0,0,8,0,0,4,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step47854 : Forces 14 118 12 [1,6,10,0,8,0,0,4,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step47855 : Forces 14 118 12 [1,6,10,11,8,0,0,4,9,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6db294914a4134473143188)] ?_
  decide +kernel

theorem step47856 : Forces 14 118 12 [1,6,10,0,8,11,0,4,9,0,0,2,3] [] Required := by
  refine priced 10004 [(333,p 0x36d9aa48d520a94730939488c41862083102),(334,p 0x36d9aa48d520a92730939478c41862083102),(1000,p 0xc94a50839c2108)] ?_
  decide +kernel

theorem step86178 : Forces 14 118 13 [1,6,10,0,8,0,11,4,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step86179 : Forces 14 118 13 [1,6,10,12,8,0,11,4,9,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xdb25292294822318a),(1,p 0xdaa5292294822318a),(1,p 0xdaa529229481e318a)] ?_
  decide +kernel

theorem step86180 : Forces 14 118 13 [1,6,10,0,8,12,11,4,9,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xdaa52922948162106)] ?_
  decide +kernel

theorem step86181 : Forces 14 118 13 [1,6,10,0,8,0,11,4,9,12,0,2,3] [] Required := by
  refine priced 42 [(2,p 0xd9ab50d5a46ad054931488c41852082902),(1,p 0xd9ab50d5a462d04c831468a41852082902),(1,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step86182 : Forces 14 118 13 [1,6,10,0,8,0,11,4,9,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47857 : Forces 14 118 12 [1,6,10,0,8,0,11,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step86178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86179⟩, True.intro⟩, step86180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86181⟩, step86182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47858 : Forces 14 118 12 [1,6,10,0,8,0,0,4,9,11,0,2,3] [] Required := by
  refine priced 10005 [(348,p 0x366ad435691ab41554931488c41862083102),(87,p 0x366ad435691ab41554931478c41852082902),(435,p 0x366ad4356918b4154c831468a41852082902),(260,p 0x4463182108)] ?_
  decide +kernel

theorem step47859 : Forces 14 118 12 [1,6,10,0,8,0,0,4,9,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25849 : Forces 14 118 11 [1,6,10,0,8,0,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47855⟩, True.intro⟩, step47856⟩, step47857⟩, True.intro⟩, True.intro⟩, step47858⟩, step47859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25850 : Forces 14 118 11 [1,6,0,10,8,0,0,4,9,0,0,2,3] [] Required := by
  refine priced 9997 [(298,p 0x6db35491aa4154c9314418834618830c2),(416,p 0x6db35491aa4154c9314418834518828c2),(119,p 0x36a94a48a5209a2318a2c418820c2),(119,p 0x1b294a26318c24318818c2),(238,p 0x1b294a22318c24318818c2)] ?_
  decide +kernel

theorem step25851 : Forces 14 118 11 [1,6,0,0,8,10,0,4,9,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step47860 : Forces 14 118 12 [1,6,0,0,8,0,10,4,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step86183 : Forces 14 118 13 [1,6,11,0,8,0,10,4,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step86184 : Forces 14 118 13 [1,6,11,12,8,0,10,4,9,0,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step86185 : Forces 14 118 13 [1,6,11,0,8,12,10,4,9,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xdaa52922948162106)] ?_
  decide +kernel

theorem step86186 : Forces 14 118 13 [1,6,11,0,8,0,10,4,9,12,0,2,3] [] Required := by
  refine priced 42 [(2,p 0xd9ab50d5a46ad054931488c41852082902),(1,p 0xd9ab50d5a462d04c831468a41852082902),(1,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step86187 : Forces 14 118 13 [1,6,11,0,8,0,10,4,9,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47861 : Forces 14 118 12 [1,6,11,0,8,0,10,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step86183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86184⟩, True.intro⟩, step86185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86186⟩, step86187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47862 : Forces 14 118 12 [1,6,0,11,8,0,10,4,9,0,0,2,3] [] Required := by
  refine priced 10000 [(545,p 0x36d9aa48d520528e4c9314418834518828c2),(182,p 0x36d96a48a520528e4c831431882c518828c2),(546,p 0x6d529491e318a24318818c2),(182,p 0x6d529491a318a24318818c2)] ?_
  decide +kernel

theorem step47863 : Forces 14 118 12 [1,6,0,0,8,11,10,4,9,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step47864 : Forces 14 118 12 [1,6,0,0,8,0,10,4,9,11,0,2,3] [] Required := by
  refine priced 5001 [(58,p 0x366ad435691ab40c59ca92629134518828c2),(291,p 0x1b356a1ab48d5a0a92629134518828c2),(58,p 0x1b356a1ab48d5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step47865 : Forces 14 118 12 [1,6,0,0,8,0,10,4,9,0,11,2,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step25852 : Forces 14 118 11 [1,6,0,0,8,0,10,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47861⟩, step47862⟩, True.intro⟩, step47863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47864⟩, step47865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25853 : Forces 14 118 11 [1,6,0,0,8,0,0,4,9,10,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682aa92628f34518828c2),(454,p 0x6cd5a86ad22d682a990628f34518828c2)] ?_
  decide +kernel

theorem step25854 : Forces 14 118 11 [1,6,0,0,8,0,0,4,9,0,10,2,3] [] Required := by
  refine priced 5002 [(345,p 0x366a9235482a992628f34518828c2),(517,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step13503 : Forces 14 118 10 [1,6,0,0,8,0,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step25848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25849⟩, step25850⟩, True.intro⟩, step25851⟩, step25852⟩, True.intro⟩, True.intro⟩, step25853⟩, step25854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25855 : Forces 14 118 11 [1,6,0,0,8,0,0,4,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step47866 : Forces 14 118 12 [1,6,10,0,8,0,0,4,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step47867 : Forces 14 118 12 [1,6,10,11,8,0,0,4,0,9,0,2,3] [] Required := by
  refine priced 10001 [(36,p 0x366ad46cd4a0daa518a20c40e61863083182),(572,p 0xd9ab51b2d282a99062873103186),(15,p 0x6cd5a8d9494154483143188),(483,p 0x6cd5a8a9494134473143188),(16,p 0x366ad454a4a09a2398a),(102,p 0x366ad45494a089e398a),(44,p 0x94a489a318a),(23,p 0x94a479a318a),(22,p 0x25291a318a)] ?_
  decide +kernel

theorem step86188 : Forces 14 118 13 [1,6,10,0,8,11,0,4,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86189 : Forces 14 118 13 [1,6,10,12,8,11,0,4,0,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step86190 : Forces 14 118 13 [1,6,10,0,8,11,12,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step86191 : Forces 14 118 13 [1,6,10,0,8,11,0,4,12,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step86192 : Forces 14 118 13 [1,6,10,0,8,11,0,4,0,9,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47868 : Forces 14 118 12 [1,6,10,0,8,11,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step86188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86189⟩, True.intro⟩, True.intro⟩, step86190⟩, True.intro⟩, step86191⟩, True.intro⟩, step86192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86193 : Forces 14 118 13 [1,6,10,0,8,0,11,4,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step86194 : Forces 14 118 13 [1,6,10,12,8,0,11,4,0,9,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x366ad464a4a0524e4483143988)] ?_
  decide +kernel

theorem step132615 : Forces 14 118 14 [1,6,10,0,8,12,11,4,0,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132616 : Forces 14 118 14 [1,6,10,13,8,12,11,4,0,9,0,2,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step132617 : Forces 14 118 14 [1,6,10,0,8,12,11,4,13,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step132618 : Forces 14 118 14 [1,6,10,0,8,12,11,4,0,9,13,2,3] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step86195 : Forces 14 118 13 [1,6,10,0,8,12,11,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step132615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132617⟩, True.intro⟩, step132618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86196 : Forces 14 118 13 [1,6,10,0,8,0,11,4,12,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step86197 : Forces 14 118 13 [1,6,10,0,8,0,11,4,0,9,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47869 : Forces 14 118 12 [1,6,10,0,8,0,11,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step86193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86194⟩, True.intro⟩, step86195⟩, True.intro⟩, True.intro⟩, step86196⟩, True.intro⟩, step86197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47870 : Forces 14 118 12 [1,6,10,0,8,0,0,4,11,9,0,2,3] [] Required := by
  refine priced 10005 [(348,p 0x366ad435691ab41554931488c41862083102),(87,p 0x366ad435691ab41554931478c41852082902),(435,p 0x366ad4356918b4154c831468a41852082902),(260,p 0x4463182108)] ?_
  decide +kernel

theorem step47871 : Forces 14 118 12 [1,6,10,0,8,0,0,4,0,9,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25856 : Forces 14 118 11 [1,6,10,0,8,0,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step47866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47867⟩, True.intro⟩, step47868⟩, step47869⟩, True.intro⟩, step47870⟩, True.intro⟩, step47871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25857 : Forces 14 118 11 [1,6,0,10,8,0,0,4,0,9,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x6cd5a8d9894154c8314418834518828c2),(1,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step47872 : Forces 14 118 12 [1,6,0,0,8,10,0,4,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step47873 : Forces 14 118 12 [1,6,11,0,8,10,0,4,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step47874 : Forces 14 118 12 [1,6,0,11,8,10,0,4,0,9,0,2,3] [] Required := by
  refine priced 10000 [(182,p 0x366ad46cd4a0a92730939441c834618830c2),(182,p 0x366ad46cd4a0a92730839441c834618830c2),(181,p 0x366ad46cd4a0a92730839441c834518828c2),(546,p 0x1b356a2a52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step86198 : Forces 14 118 13 [1,6,0,0,8,10,11,4,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step86199 : Forces 14 118 13 [1,6,12,0,8,10,11,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step86200 : Forces 14 118 13 [1,6,0,12,8,10,11,4,0,9,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step86201 : Forces 14 118 13 [1,6,0,0,8,10,11,4,12,9,0,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step86202 : Forces 14 118 13 [1,6,0,0,8,10,11,4,0,9,12,2,3] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step47875 : Forces 14 118 12 [1,6,0,0,8,10,11,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step86198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86199⟩, step86200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86201⟩, True.intro⟩, step86202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47876 : Forces 14 118 12 [1,6,0,0,8,10,0,4,11,9,0,2,3] [] Required := by
  refine priced 9997 [(625,p 0x366ad435691ab41528e612729134518828c2),(208,p 0x366ad435691ab41524e610728d2c518828c2)] ?_
  decide +kernel

theorem step47877 : Forces 14 118 12 [1,6,0,0,8,10,0,4,0,9,11,2,3] [] Required := by
  refine priced 10000 [(476,p 0xd9a941524e610729134518828c2),(476,p 0x5494a0890730d24318818c2),(477,p 0x5494a088e730b24318818c2),(476,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step25858 : Forces 14 118 11 [1,6,0,0,8,10,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step47872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47873⟩, step47874⟩, True.intro⟩, True.intro⟩, step47875⟩, True.intro⟩, step47876⟩, True.intro⟩, step47877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47878 : Forces 14 118 12 [1,6,0,0,8,0,10,4,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step86203 : Forces 14 118 13 [1,6,11,0,8,0,10,4,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step86204 : Forces 14 118 13 [1,6,11,12,8,0,10,4,0,9,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x366ad464a4a0524e4483143988)] ?_
  decide +kernel

theorem step132619 : Forces 14 118 14 [1,6,11,0,8,12,10,4,0,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132620 : Forces 14 118 14 [1,6,11,13,8,12,10,4,0,9,0,2,3] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step132621 : Forces 14 118 14 [1,6,11,0,8,12,10,4,13,9,0,2,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step132622 : Forces 14 118 14 [1,6,11,0,8,12,10,4,0,9,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step86205 : Forces 14 118 13 [1,6,11,0,8,12,10,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step132619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132621⟩, True.intro⟩, step132622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86206 : Forces 14 118 13 [1,6,11,0,8,0,10,4,12,9,0,2,3] [] Required := by
  refine priced 42 [(2,p 0xd9ab50d5a46ad054931488c41852082902),(1,p 0xd9ab50d5a462d04c831468a41852082902),(1,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step86207 : Forces 14 118 13 [1,6,11,0,8,0,10,4,0,9,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47879 : Forces 14 118 12 [1,6,11,0,8,0,10,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step86203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86204⟩, True.intro⟩, step86205⟩, True.intro⟩, True.intro⟩, step86206⟩, True.intro⟩, step86207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47880 : Forces 14 118 12 [1,6,0,11,8,0,10,4,0,9,0,2,3] [] Required := by
  refine priced 10001 [(446,p 0x366ad46cd4a0524e4c8314418834518828c2),(90,p 0x366ad464a4a0524e44831439882c518828c2),(89,p 0x366ad464a4a0524e44831431882c518828c2),(89,p 0x366ad454a4a0524e44831431882c518828c2),(447,p 0x366ad454a4a04a4e44831431882c418820c2)] ?_
  decide +kernel

theorem step47881 : Forces 14 118 12 [1,6,0,0,8,11,10,4,0,9,0,2,3] [] Required := by
  refine priced 10004 [(152,p 0x366ad46cd4a0524e292612929134518828c2),(909,p 0xd9ab515292814938d2c418820c2),(151,p 0xd9ab515292812938d24418820c2),(303,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step47882 : Forces 14 118 12 [1,6,0,0,8,0,10,4,11,9,0,2,3] [] Required := by
  refine priced 5001 [(58,p 0x366ad435691ab40c59ca92629134518828c2),(291,p 0x1b356a1ab48d5a0a92629134518828c2),(58,p 0x1b356a1ab48d5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step47883 : Forces 14 118 12 [1,6,0,0,8,0,10,4,0,9,11,2,3] [] Required := by
  refine priced 10000 [(294,p 0xd9a940a49c99062912c518828c2),(882,p 0x5494a088c628b24318818c2),(295,p 0x5494a078c628b24318818c2),(882,p 0x5494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step25859 : Forces 14 118 11 [1,6,0,0,8,0,10,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step47878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47879⟩, step47880⟩, True.intro⟩, step47881⟩, True.intro⟩, True.intro⟩, step47882⟩, True.intro⟩, step47883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25860 : Forces 14 118 11 [1,6,0,0,8,0,0,4,10,9,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682aa92628f34518828c2),(454,p 0x6cd5a86ad22d682a990628f34518828c2)] ?_
  decide +kernel

theorem step25861 : Forces 14 118 11 [1,6,0,0,8,0,0,4,0,9,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step13504 : Forces 14 118 10 [1,6,0,0,8,0,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step25855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25856⟩, step25857⟩, True.intro⟩, step25858⟩, step25859⟩, True.intro⟩, step25860⟩, True.intro⟩, step25861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25862 : Forces 14 118 11 [1,6,0,0,8,0,0,4,0,0,9,2,3] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step25863 : Forces 14 118 11 [1,6,10,0,8,0,0,4,0,0,9,2,3] [] Required := by
  refine priced 2 [(1,p 0x2e99294113463142908)] ?_
  decide +kernel

theorem step86208 : Forces 14 118 13 [1,6,0,10,8,0,0,4,0,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step86209 : Forces 14 118 13 [1,6,12,10,8,0,0,4,0,0,9,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step132623 : Forces 14 118 14 [1,6,0,10,8,12,0,4,0,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step132624 : Forces 14 118 14 [1,6,13,10,8,12,0,4,0,0,9,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step132625 : Forces 14 118 14 [1,6,0,10,8,12,13,4,0,0,9,2,3] [] Required := by
  refine priced 9998 [(294,p 0x36d9a940a49c4a4c34518828c2),(882,p 0x1b54a4a04a4e2c418820c2),(883,p 0x154c94a018c6)] ?_
  decide +kernel

theorem step132626 : Forces 14 118 14 [1,6,0,10,8,12,0,4,13,0,9,2,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step132627 : Forces 14 118 14 [1,6,0,10,8,12,0,4,0,13,9,2,3] [] Required := by
  refine priced 10002 [(625,p 0x6cd4a0a92730839441c834518828c2),(938,p 0x1325282239cc24318818c2),(312,p 0x39ce)] ?_
  decide +kernel

theorem step86210 : Forces 14 118 13 [1,6,0,10,8,12,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step132623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132625⟩, True.intro⟩, step132626⟩, step132627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86211 : Forces 14 118 13 [1,6,0,10,8,0,12,4,0,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step86212 : Forces 14 118 13 [1,6,0,10,8,0,0,4,12,0,9,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa4154c8314398834518828c2),(1,p 0x294a22318c24318818c2),(2,p 0x529444631818c6)] ?_
  decide +kernel

theorem step86213 : Forces 14 118 13 [1,6,0,10,8,0,0,4,0,12,9,2,3] [] Required := by
  refine priced 10001 [(323,p 0xd9a94154c8314418834518828c2),(967,p 0xb94941344731431882c418820c2),(645,p 0x1e318c)] ?_
  decide +kernel

theorem step47884 : Forces 14 118 12 [1,6,0,10,8,0,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step86208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86209⟩, True.intro⟩, True.intro⟩, step86210⟩, step86211⟩, True.intro⟩, step86212⟩, step86213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25864 : Forces 14 118 11 [1,6,0,10,8,0,0,4,0,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step47884
  decide +kernel

theorem step86214 : Forces 14 118 13 [1,6,0,0,8,10,0,4,0,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step86215 : Forces 14 118 13 [1,6,12,0,8,10,0,4,0,0,9,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step132628 : Forces 14 118 14 [1,6,0,12,8,10,0,4,0,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step132629 : Forces 14 118 14 [1,6,13,12,8,10,0,4,0,0,9,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step132630 : Forces 14 118 14 [1,6,0,12,8,10,13,4,0,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step132631 : Forces 14 118 14 [1,6,0,12,8,10,0,4,13,0,9,2,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step132632 : Forces 14 118 14 [1,6,0,12,8,10,0,4,0,13,9,2,3] [] Required := by
  refine priced 9997 [(526,p 0x6cd4a0a92730839441c834518828c2),(1053,p 0x1325282239cc1c318818c2),(526,p 0x4c94a041ce1c318818c2)] ?_
  decide +kernel

theorem step86216 : Forces 14 118 13 [1,6,0,12,8,10,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step132628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132630⟩, True.intro⟩, step132631⟩, step132632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86217 : Forces 14 118 13 [1,6,0,0,8,10,12,4,0,0,9,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x6d5292812938d24418820c2),(1428,p 0x55325281218c6)] ?_
  decide +kernel

theorem step86218 : Forces 14 118 13 [1,6,0,0,8,10,0,4,12,0,9,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa41324e610728d34518828c2),(1,p 0x294a10738b1c318818c2),(3,p 0x529420e71218c6)] ?_
  decide +kernel

theorem step86219 : Forces 14 118 13 [1,6,0,0,8,10,0,4,0,12,9,2,3] [] Required := by
  refine priced 9999 [(357,p 0xd9a941524e612729134518828c2),(714,p 0x5494a0890730b1c318818c2),(1429,p 0x13252810738b1c318818c2)] ?_
  decide +kernel

theorem step47885 : Forces 14 118 12 [1,6,0,0,8,10,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step86214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86215⟩, step86216⟩, True.intro⟩, True.intro⟩, step86217⟩, True.intro⟩, step86218⟩, step86219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25865 : Forces 14 118 11 [1,6,0,0,8,10,0,4,0,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step47885
  decide +kernel

theorem step25866 : Forces 14 118 11 [1,6,0,0,8,0,10,4,0,0,9,2,3] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step25867 : Forces 14 118 11 [1,6,0,0,8,0,0,4,10,0,9,2,3] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step25868 : Forces 14 118 11 [1,6,0,0,8,0,0,4,0,10,9,2,3] [] Required := by
  refine priced 3 [(1,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step13505 : Forces 14 118 10 [1,6,0,0,8,0,0,4,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step25862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25863⟩, step25864⟩, True.intro⟩, step25865⟩, step25866⟩, True.intro⟩, step25867⟩, step25868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13506 : Forces 14 118 10 [1,6,0,0,0,8,0,4,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step25869 : Forces 14 118 11 [1,6,9,0,0,8,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step25870 : Forces 14 118 11 [1,6,9,10,0,8,0,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6d529282641cc3c62902946)] ?_
  decide +kernel

theorem step47886 : Forces 14 118 12 [1,6,9,0,10,8,0,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step47887 : Forces 14 118 12 [1,6,9,11,10,8,0,4,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step47888 : Forces 14 118 12 [1,6,9,0,10,8,11,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step47889 : Forces 14 118 12 [1,6,9,0,10,8,0,4,11,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step86220 : Forces 14 118 13 [1,6,9,0,10,8,0,4,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86221 : Forces 14 118 13 [1,6,9,12,10,8,0,4,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step86222 : Forces 14 118 13 [1,6,9,0,10,8,12,4,0,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step86223 : Forces 14 118 13 [1,6,9,0,10,8,0,4,12,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step86224 : Forces 14 118 13 [1,6,9,0,10,8,0,4,0,11,12,2,3] [] Required := by
  refine priced 9999 [(833,p 0x54a4a0890730739468a41842082102),(1667,p 0x992940839c2108),(833,p 0x992940739c2108),(1667,p 0x12948739c2108)] ?_
  decide +kernel

theorem step47890 : Forces 14 118 12 [1,6,9,0,10,8,0,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step86220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86221⟩, True.intro⟩, True.intro⟩, step86222⟩, True.intro⟩, step86223⟩, True.intro⟩, step86224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47891 : Forces 14 118 12 [1,6,9,0,10,8,0,4,0,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25871 : Forces 14 118 11 [1,6,9,0,10,8,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47887⟩, True.intro⟩, True.intro⟩, step47888⟩, True.intro⟩, step47889⟩, step47890⟩, step47891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25872 : Forces 14 118 11 [1,6,9,0,0,8,10,4,0,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6db54a4a04a4e25262268a41842082102),(1,p 0x6d55494a06922106)] ?_
  decide +kernel

theorem step47892 : Forces 14 118 12 [1,6,9,0,0,8,0,4,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step47893 : Forces 14 118 12 [1,6,9,11,0,8,0,4,10,0,0,2,3] [] Required := by
  refine priced 10000 [(1333,p 0xdb6529229482641cc3462902946),(667,p 0xdaa529229482641cc3462902946)] ?_
  decide +kernel

theorem step86225 : Forces 14 118 13 [1,6,9,0,11,8,0,4,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step86226 : Forces 14 118 13 [1,6,9,12,11,8,0,4,10,0,0,2,3] [] Required := by
  refine priced 10002 [(667,p 0x36d9aa48d520a92730939441c8),(166,p 0x1b6ca52452904c939841ca),(334,p 0x6ca52841ce)] ?_
  decide +kernel

theorem step86227 : Forces 14 118 13 [1,6,9,0,11,8,12,4,10,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step86228 : Forces 14 118 13 [1,6,9,0,11,8,0,4,10,12,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x1b356a1ab48d5a0a94730939488c41862083102),(185,p 0x1b356a1ab48d5a0a92730839468c41852082902),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step86229 : Forces 14 118 13 [1,6,9,0,11,8,0,4,10,0,12,2,3] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step47894 : Forces 14 118 12 [1,6,9,0,11,8,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step86225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86226⟩, True.intro⟩, True.intro⟩, step86227⟩, True.intro⟩, True.intro⟩, step86228⟩, step86229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47895 : Forces 14 118 12 [1,6,9,0,0,8,11,4,10,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step47896 : Forces 14 118 12 [1,6,9,0,0,8,0,4,10,11,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad435691ab41528e62678c41862083102),(132,p 0x366ad435691ab41528e62268c41852082902),(263,p 0xd98b51320e61a58841842082102),(263,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step47897 : Forces 14 118 12 [1,6,9,0,0,8,0,4,10,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25873 : Forces 14 118 11 [1,6,9,0,0,8,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47893⟩, step47894⟩, True.intro⟩, step47895⟩, True.intro⟩, True.intro⟩, step47896⟩, step47897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47898 : Forces 14 118 12 [1,6,9,0,0,8,0,4,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step47899 : Forces 14 118 12 [1,6,9,11,0,8,0,4,0,10,0,2,3] [] Required := by
  refine priced 10002 [(278,p 0x366ad454a4a0a92731118a40c51852882942),(1389,p 0xd9ab51529282641cc3462902946),(277,p 0x992940839c294a)] ?_
  decide +kernel

theorem step86230 : Forces 14 118 13 [1,6,9,0,11,8,0,4,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86231 : Forces 14 118 13 [1,6,9,12,11,8,0,4,0,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step86232 : Forces 14 118 13 [1,6,9,0,11,8,12,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step86233 : Forces 14 118 13 [1,6,9,0,11,8,0,4,12,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step86234 : Forces 14 118 13 [1,6,9,0,11,8,0,4,0,10,12,2,3] [] Required := by
  refine priced 9999 [(833,p 0x54a4a0890730739468a41842082102),(1667,p 0x992940839c2108),(833,p 0x992940739c2108),(1667,p 0x12948739c2108)] ?_
  decide +kernel

theorem step47900 : Forces 14 118 12 [1,6,9,0,11,8,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step86230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86231⟩, True.intro⟩, True.intro⟩, step86232⟩, True.intro⟩, step86233⟩, True.intro⟩, step86234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47901 : Forces 14 118 12 [1,6,9,0,0,8,11,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step47902 : Forces 14 118 12 [1,6,9,0,0,8,0,4,11,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step47903 : Forces 14 118 12 [1,6,9,0,0,8,0,4,0,10,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25874 : Forces 14 118 11 [1,6,9,0,0,8,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step47898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47899⟩, step47900⟩, True.intro⟩, step47901⟩, True.intro⟩, step47902⟩, True.intro⟩, step47903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25875 : Forces 14 118 11 [1,6,9,0,0,8,0,4,0,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13507 : Forces 14 118 10 [1,6,9,0,0,8,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25870⟩, step25871⟩, True.intro⟩, step25872⟩, True.intro⟩, step25873⟩, step25874⟩, step25875⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
