import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13063 : Forces 14 118 10 [1,6,0,4,0,8,0,0,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e622394834518828c2),(2,p 0x1b6d555320e61e314824418820c2),(2,p 0x6d54d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step13064 : Forces 14 118 10 [1,6,9,4,0,8,0,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(116,p 0xdb6dae99273111ca40c51862883142),(117,p 0xdb6baa990730f18a40c51862883142),(1046,p 0x1b6d555320e61e3148),(116,p 0x1b6d555120e61e3148),(349,p 0x1b5554d120e61a3148)] ?_
  decide +kernel

theorem step13065 : Forces 14 118 10 [1,6,0,4,9,8,0,0,0,0,0,2,3] [] Required := by
  refine priced 9998 [(189,p 0xdb6daea92730839441c83c618830c2),(566,p 0xdb6daea92730839439c834518828c2),(188,p 0xdb6daa992730839439c834518828c2),(378,p 0x316b2239ce)] ?_
  decide +kernel

theorem step24467 : Forces 14 118 11 [1,6,0,4,0,8,9,0,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24468 : Forces 14 118 11 [1,6,10,4,0,8,9,0,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step24469 : Forces 14 118 11 [1,6,0,4,10,8,9,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(417,p 0x6db6d92907128308414420834518828c2),(416,p 0x1b6d954941c4a0c2c418820c2),(417,p 0x1b6554c941c420c2c418820c2)] ?_
  decide +kernel

theorem step45296 : Forces 14 118 12 [1,6,0,4,0,8,9,10,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step45297 : Forces 14 118 12 [1,6,11,4,0,8,9,10,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step45298 : Forces 14 118 12 [1,6,0,4,11,8,9,10,0,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step83812 : Forces 14 118 13 [1,6,0,4,0,8,9,10,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83813 : Forces 14 118 13 [1,6,12,4,0,8,9,10,11,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step83814 : Forces 14 118 13 [1,6,0,4,12,8,9,10,11,0,0,2,3] [] Required := by
  refine priced 10004 [(938,p 0x36d9aa48a520528e2c518828c2),(312,p 0xdaa529224418818c2),(625,p 0x5ad6)] ?_
  decide +kernel

theorem step131311 : Forces 14 118 14 [1,6,0,4,0,8,9,10,11,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step131312 : Forces 14 118 14 [1,6,13,4,0,8,9,10,11,12,0,2,3] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step131313 : Forces 14 118 14 [1,6,0,4,13,8,9,10,11,12,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step131314 : Forces 14 118 14 [1,6,0,4,0,8,9,10,11,12,13,2,3] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step83815 : Forces 14 118 13 [1,6,0,4,0,8,9,10,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step131311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131312⟩, True.intro⟩, step131313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83816 : Forces 14 118 13 [1,6,0,4,0,8,9,10,11,0,12,2,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step45299 : Forces 14 118 12 [1,6,0,4,0,8,9,10,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step83812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83813⟩, True.intro⟩, step83814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83815⟩, step83816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45300 : Forces 14 118 12 [1,6,0,4,0,8,9,10,0,11,0,2,3] [] Required := by
  refine priced 10005 [(455,p 0x366ad46cb4a0524e292622414834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step45301 : Forces 14 118 12 [1,6,0,4,0,8,9,10,0,0,11,2,3] [] Required := by
  refine priced 13 [(1,p 0x1b64a4a04a4e25261e39482c418820c2),(1,p 0xdaa4a5025271e394824418820c2)] ?_
  decide +kernel

theorem step24470 : Forces 14 118 11 [1,6,0,4,0,8,9,10,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45297⟩, True.intro⟩, step45298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45299⟩, step45300⟩, step45301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45302 : Forces 14 118 12 [1,6,0,4,0,8,9,0,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step45303 : Forces 14 118 12 [1,6,11,4,0,8,9,0,10,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step45304 : Forces 14 118 12 [1,6,0,4,11,8,9,0,10,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128308414420834518828c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step83817 : Forces 14 118 13 [1,6,0,4,0,8,9,11,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83818 : Forces 14 118 13 [1,6,12,4,0,8,9,11,10,0,0,2,3] [] Required := by
  refine priced 10002 [(435,p 0x36b94a48a52078c520528c2944),(435,p 0xdae529229481a3148),(1304,p 0xdae529229481a2948),(435,p 0xdaa529229481a2948)] ?_
  decide +kernel

theorem step83819 : Forces 14 118 13 [1,6,0,4,12,8,9,11,10,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step131315 : Forces 14 118 14 [1,6,0,4,0,8,9,11,10,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step131316 : Forces 14 118 14 [1,6,13,4,0,8,9,11,10,12,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step131317 : Forces 14 118 14 [1,6,0,4,13,8,9,11,10,12,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step131318 : Forces 14 118 14 [1,6,0,4,0,8,9,11,10,12,13,2,3] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step83820 : Forces 14 118 13 [1,6,0,4,0,8,9,11,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step131315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131316⟩, True.intro⟩, step131317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83821 : Forces 14 118 13 [1,6,0,4,0,8,9,11,10,0,12,2,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step45305 : Forces 14 118 12 [1,6,0,4,0,8,9,11,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step83817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83818⟩, True.intro⟩, step83819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83820⟩, step83821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45306 : Forces 14 118 12 [1,6,0,4,0,8,9,0,10,11,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x366ad435692a520e25061e394834518828c2),(1,p 0x366ad431692a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step45307 : Forces 14 118 12 [1,6,0,4,0,8,9,0,10,0,11,2,3] [] Required := by
  refine priced 13 [(1,p 0x1b31492a4a0e25061e39482c418820c2),(1,p 0x1b2949264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step24471 : Forces 14 118 11 [1,6,0,4,0,8,9,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step45302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45303⟩, True.intro⟩, step45304⟩, True.intro⟩, True.intro⟩, step45305⟩, True.intro⟩, step45306⟩, step45307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24472 : Forces 14 118 11 [1,6,0,4,0,8,9,0,0,10,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x6cd5a8daa520e250622394834518828c2),(435,p 0x6cd5a8caa4a0e25061e39482c418820c2),(434,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24473 : Forces 14 118 11 [1,6,0,4,0,8,9,0,0,0,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x36ba64a0e21061e394824418820c2),(1666,p 0x264210)] ?_
  decide +kernel

theorem step13066 : Forces 14 118 10 [1,6,0,4,0,8,9,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24468⟩, True.intro⟩, step24469⟩, True.intro⟩, True.intro⟩, step24470⟩, step24471⟩, step24472⟩, step24473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24474 : Forces 14 118 11 [1,6,0,4,0,8,0,9,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step24475 : Forces 14 118 11 [1,6,10,4,0,8,0,9,0,0,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x1b6d529282641cc3c62902946),(666,p 0xdb6a94941320e61e3148),(667,p 0xdaaa9294111ce61a3148)] ?_
  decide +kernel

theorem step24476 : Forces 14 118 11 [1,6,0,4,10,8,0,9,0,0,0,2,3] [] Required := by
  refine priced 10001 [(333,p 0x6db6cb4a0a92730839441c834518828c2),(334,p 0x6db6cb4a0a92730839439c834518828c2),(333,p 0x6db64a4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step45308 : Forces 14 118 12 [1,6,0,4,0,8,10,9,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step45309 : Forces 14 118 12 [1,6,11,4,0,8,10,9,0,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step45310 : Forces 14 118 12 [1,6,0,4,11,8,10,9,0,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step83822 : Forces 14 118 13 [1,6,0,4,0,8,10,9,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83823 : Forces 14 118 13 [1,6,12,4,0,8,10,9,11,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step83824 : Forces 14 118 13 [1,6,0,4,12,8,10,9,11,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step131319 : Forces 14 118 14 [1,6,0,4,0,8,10,9,11,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step131320 : Forces 14 118 14 [1,6,13,4,0,8,10,9,11,12,0,2,3] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step131321 : Forces 14 118 14 [1,6,0,4,13,8,10,9,11,12,0,2,3] [] Required := by
  refine priced 9999 [(444,p 0xd9ab50d5a45ad02c518828c2),(223,p 0x6cd5a85ad22c518828c2),(666,p 0x366ad424418820c2)] ?_
  decide +kernel

theorem step131322 : Forces 14 118 14 [1,6,0,4,0,8,10,9,11,12,13,2,3] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step83825 : Forces 14 118 13 [1,6,0,4,0,8,10,9,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step131319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131320⟩, True.intro⟩, step131321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131323 : Forces 14 118 14 [1,6,0,4,0,8,10,9,11,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step131324 : Forces 14 118 14 [1,6,13,4,0,8,10,9,11,0,12,2,3] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step131325 : Forces 14 118 14 [1,6,0,4,13,8,10,9,11,0,12,2,3] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step131326 : Forces 14 118 14 [1,6,0,4,0,8,10,9,11,13,12,2,3] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step83826 : Forces 14 118 13 [1,6,0,4,0,8,10,9,11,0,12,2,3] [] Required := by
  refine splitGap ?_ step131323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131324⟩, True.intro⟩, step131325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45311 : Forces 14 118 12 [1,6,0,4,0,8,10,9,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step83822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83823⟩, True.intro⟩, step83824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83825⟩, step83826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45312 : Forces 14 118 12 [1,6,0,4,0,8,10,9,0,11,0,2,3] [] Required := by
  refine priced 10005 [(455,p 0x366ad46cb4a0524e292622414834518828c2),(909,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step83827 : Forces 14 118 13 [1,6,0,4,0,8,10,9,0,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step83828 : Forces 14 118 13 [1,6,12,4,0,8,10,9,0,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step83829 : Forces 14 118 13 [1,6,0,4,12,8,10,9,0,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step159872 : Forces 14 118 15 [1,6,0,4,0,8,10,9,12,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159873 : Forces 14 118 15 [1,6,14,4,0,8,10,9,12,0,11,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step159874 : Forces 14 118 15 [1,6,0,4,14,8,10,9,12,0,11,2,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step159875 : Forces 14 118 15 [1,6,0,4,0,8,10,9,12,14,11,2,3] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step131327 : Forces 14 118 14 [1,6,0,4,0,8,10,9,12,0,11,2,3] [] Required := by
  refine splitGap ?_ step159872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159873⟩, True.intro⟩, step159874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83830 : Forces 14 118 13 [1,6,0,4,0,8,10,9,12,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131327
  decide +kernel

theorem step83831 : Forces 14 118 13 [1,6,0,4,0,8,10,9,0,12,11,2,3] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step45313 : Forces 14 118 12 [1,6,0,4,0,8,10,9,0,0,11,2,3] [] Required := by
  refine splitGap ?_ step83827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83828⟩, True.intro⟩, step83829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83830⟩, step83831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24477 : Forces 14 118 11 [1,6,0,4,0,8,10,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45309⟩, True.intro⟩, step45310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45311⟩, step45312⟩, step45313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45314 : Forces 14 118 12 [1,6,0,4,0,8,0,9,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step45315 : Forces 14 118 12 [1,6,11,4,0,8,0,9,10,0,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x6d9294914a41120e61a3148),(1,p 0x36a94a49120e61a3148)] ?_
  decide +kernel

theorem step45316 : Forces 14 118 12 [1,6,0,4,11,8,0,9,10,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step45317 : Forces 14 118 12 [1,6,0,4,0,8,11,9,10,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step45318 : Forces 14 118 12 [1,6,0,4,0,8,0,9,10,11,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(555,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step83832 : Forces 14 118 13 [1,6,0,4,0,8,0,9,10,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83833 : Forces 14 118 13 [1,6,12,4,0,8,0,9,10,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step83834 : Forces 14 118 13 [1,6,0,4,12,8,0,9,10,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step159876 : Forces 14 118 15 [1,6,0,4,0,8,12,9,10,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159877 : Forces 14 118 15 [1,6,14,4,0,8,12,9,10,0,11,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step173364 : Forces 14 118 16 [1,6,0,4,14,8,12,9,10,0,11,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173365 : Forces 14 118 16 [1,6,15,4,14,8,12,9,10,0,11,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step173366 : Forces 14 118 16 [1,6,0,4,14,8,12,9,10,15,11,2,3] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step159878 : Forces 14 118 15 [1,6,0,4,14,8,12,9,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step173364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159879 : Forces 14 118 15 [1,6,0,4,0,8,12,9,10,14,11,2,3] [] Required := by
  refine priced 20 [(1,p 0x2239482c418820c2),(1,p 0x1e39482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step131328 : Forces 14 118 14 [1,6,0,4,0,8,12,9,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step159876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159877⟩, True.intro⟩, step159878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83835 : Forces 14 118 13 [1,6,0,4,0,8,12,9,10,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131328
  decide +kernel

theorem step83836 : Forces 14 118 13 [1,6,0,4,0,8,0,9,10,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step45319 : Forces 14 118 12 [1,6,0,4,0,8,0,9,10,0,11,2,3] [] Required := by
  refine splitGap ?_ step83832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83833⟩, True.intro⟩, step83834⟩, True.intro⟩, step83835⟩, True.intro⟩, True.intro⟩, step83836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24478 : Forces 14 118 11 [1,6,0,4,0,8,0,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step45314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45315⟩, True.intro⟩, step45316⟩, True.intro⟩, step45317⟩, True.intro⟩, True.intro⟩, step45318⟩, step45319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24479 : Forces 14 118 11 [1,6,0,4,0,8,0,9,0,10,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step45320 : Forces 14 118 12 [1,6,0,4,0,8,0,9,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step45321 : Forces 14 118 12 [1,6,11,4,0,8,0,9,0,0,10,2,3] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step45322 : Forces 14 118 12 [1,6,0,4,11,8,0,9,0,0,10,2,3] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step45323 : Forces 14 118 12 [1,6,0,4,0,8,11,9,0,0,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0xdaa4a5025271e314824418820c2),(1666,p 0x5494a4294a),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step131329 : Forces 14 118 14 [1,6,0,4,0,8,0,9,11,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step131330 : Forces 14 118 14 [1,6,13,4,0,8,0,9,11,0,10,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step131331 : Forces 14 118 14 [1,6,0,4,13,8,0,9,11,0,10,2,3] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step159880 : Forces 14 118 15 [1,6,0,4,0,8,13,9,11,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159881 : Forces 14 118 15 [1,6,14,4,0,8,13,9,11,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step159882 : Forces 14 118 15 [1,6,0,4,14,8,13,9,11,0,10,2,3] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step159883 : Forces 14 118 15 [1,6,0,4,0,8,13,9,11,14,10,2,3] [] Required := by
  refine priced 20 [(1,p 0x2239482c418820c2),(1,p 0x1e39482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step131332 : Forces 14 118 14 [1,6,0,4,0,8,13,9,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step159880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159881⟩, True.intro⟩, step159882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131333 : Forces 14 118 14 [1,6,0,4,0,8,0,9,11,13,10,2,3] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step83837 : Forces 14 118 13 [1,6,0,4,0,8,0,9,11,0,10,2,3] [] Required := by
  refine splitGap ?_ step131329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131330⟩, True.intro⟩, step131331⟩, True.intro⟩, step131332⟩, True.intro⟩, True.intro⟩, step131333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45324 : Forces 14 118 12 [1,6,0,4,0,8,0,9,11,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step83837
  decide +kernel

theorem step45325 : Forces 14 118 12 [1,6,0,4,0,8,0,9,0,11,10,2,3] [] Required := by
  refine priced 50 [(2,p 0xd9a941524e622414834518828c2),(4,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step24480 : Forces 14 118 11 [1,6,0,4,0,8,0,9,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step45320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45321⟩, True.intro⟩, step45322⟩, True.intro⟩, step45323⟩, True.intro⟩, step45324⟩, step45325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13067 : Forces 14 118 10 [1,6,0,4,0,8,0,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step24474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24475⟩, True.intro⟩, step24476⟩, True.intro⟩, step24477⟩, True.intro⟩, step24478⟩, step24479⟩, step24480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24481 : Forces 14 118 11 [1,6,0,4,0,8,0,0,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step24482 : Forces 14 118 11 [1,6,10,4,0,8,0,0,9,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xdaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step24483 : Forces 14 118 11 [1,6,0,4,10,8,0,0,9,0,0,2,3] [] Required := by
  refine priced 10001 [(455,p 0x6db354932a92730939441c834618830c2),(227,p 0x6db35492ea92730839439c834518828c2),(227,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step45326 : Forces 14 118 12 [1,6,0,4,0,8,10,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step45327 : Forces 14 118 12 [1,6,11,4,0,8,10,0,9,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step45328 : Forces 14 118 12 [1,6,0,4,11,8,10,0,9,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128308414420834518828c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step83838 : Forces 14 118 13 [1,6,0,4,0,8,10,11,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83839 : Forces 14 118 13 [1,6,12,4,0,8,10,11,9,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step83840 : Forces 14 118 13 [1,6,0,4,12,8,10,11,9,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step83841 : Forces 14 118 13 [1,6,0,4,0,8,10,11,9,12,0,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step131334 : Forces 14 118 14 [1,6,0,4,0,8,10,11,9,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step131335 : Forces 14 118 14 [1,6,13,4,0,8,10,11,9,0,12,2,3] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step131336 : Forces 14 118 14 [1,6,0,4,13,8,10,11,9,0,12,2,3] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step131337 : Forces 14 118 14 [1,6,0,4,0,8,10,11,9,13,12,2,3] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step83842 : Forces 14 118 13 [1,6,0,4,0,8,10,11,9,0,12,2,3] [] Required := by
  refine splitGap ?_ step131334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131335⟩, True.intro⟩, step131336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45329 : Forces 14 118 12 [1,6,0,4,0,8,10,11,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step83838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83839⟩, True.intro⟩, step83840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83841⟩, step83842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45330 : Forces 14 118 12 [1,6,0,4,0,8,10,0,9,11,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x366ad435692a520e25061e394834518828c2),(1,p 0x366ad431692a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step83843 : Forces 14 118 13 [1,6,0,4,0,8,10,0,9,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step83844 : Forces 14 118 13 [1,6,12,4,0,8,10,0,9,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step83845 : Forces 14 118 13 [1,6,0,4,12,8,10,0,9,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step159884 : Forces 14 118 15 [1,6,0,4,0,8,10,12,9,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159885 : Forces 14 118 15 [1,6,14,4,0,8,10,12,9,0,11,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step159886 : Forces 14 118 15 [1,6,0,4,14,8,10,12,9,0,11,2,3] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step159887 : Forces 14 118 15 [1,6,0,4,0,8,10,12,9,14,11,2,3] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step131338 : Forces 14 118 14 [1,6,0,4,0,8,10,12,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step159884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159885⟩, True.intro⟩, step159886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83846 : Forces 14 118 13 [1,6,0,4,0,8,10,12,9,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131338
  decide +kernel

theorem step83847 : Forces 14 118 13 [1,6,0,4,0,8,10,0,9,12,11,2,3] [] Required := by
  refine priced 10001 [(417,p 0x32520e250622414834518828c2),(416,p 0x2a4a0e25061e39482c418820c2),(417,p 0x264a0e21061a31482c418820c2)] ?_
  decide +kernel

theorem step45331 : Forces 14 118 12 [1,6,0,4,0,8,10,0,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step83843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83844⟩, True.intro⟩, step83845⟩, True.intro⟩, True.intro⟩, step83846⟩, True.intro⟩, step83847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24484 : Forces 14 118 11 [1,6,0,4,0,8,10,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step45326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45327⟩, True.intro⟩, step45328⟩, True.intro⟩, True.intro⟩, step45329⟩, True.intro⟩, step45330⟩, step45331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45332 : Forces 14 118 12 [1,6,0,4,0,8,0,10,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step45333 : Forces 14 118 12 [1,6,11,4,0,8,0,10,9,0,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x6d9294914a41120e61a3148),(1,p 0x36a94a49120e61a3148)] ?_
  decide +kernel

theorem step45334 : Forces 14 118 12 [1,6,0,4,11,8,0,10,9,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step45335 : Forces 14 118 12 [1,6,0,4,0,8,11,10,9,0,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step45336 : Forces 14 118 12 [1,6,0,4,0,8,0,10,9,11,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(555,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step83848 : Forces 14 118 13 [1,6,0,4,0,8,0,10,9,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83849 : Forces 14 118 13 [1,6,12,4,0,8,0,10,9,0,11,2,3] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step83850 : Forces 14 118 13 [1,6,0,4,12,8,0,10,9,0,11,2,3] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step159888 : Forces 14 118 15 [1,6,0,4,0,8,12,10,9,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159889 : Forces 14 118 15 [1,6,14,4,0,8,12,10,9,0,11,2,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step159890 : Forces 14 118 15 [1,6,0,4,14,8,12,10,9,0,11,2,3] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step159891 : Forces 14 118 15 [1,6,0,4,0,8,12,10,9,14,11,2,3] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step131339 : Forces 14 118 14 [1,6,0,4,0,8,12,10,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step159888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159889⟩, True.intro⟩, step159890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83851 : Forces 14 118 13 [1,6,0,4,0,8,12,10,9,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step131339
  decide +kernel

theorem step83852 : Forces 14 118 13 [1,6,0,4,0,8,0,10,9,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step45337 : Forces 14 118 12 [1,6,0,4,0,8,0,10,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step83848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83849⟩, True.intro⟩, step83850⟩, True.intro⟩, step83851⟩, True.intro⟩, True.intro⟩, step83852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24485 : Forces 14 118 11 [1,6,0,4,0,8,0,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step45332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45333⟩, True.intro⟩, step45334⟩, True.intro⟩, step45335⟩, True.intro⟩, True.intro⟩, step45336⟩, step45337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24486 : Forces 14 118 11 [1,6,0,4,0,8,0,0,9,10,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad255524e61e394834518828c2),(370,p 0x6cd5a86ad255524e61e39482c418820c2)] ?_
  decide +kernel

theorem step45338 : Forces 14 118 12 [1,6,0,4,0,8,0,0,9,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step45339 : Forces 14 118 12 [1,6,11,4,0,8,0,0,9,0,10,2,3] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step45340 : Forces 14 118 12 [1,6,0,4,11,8,0,0,9,0,10,2,3] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step45341 : Forces 14 118 12 [1,6,0,4,0,8,11,0,9,0,10,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step131340 : Forces 14 118 14 [1,6,0,4,0,8,0,11,9,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step131341 : Forces 14 118 14 [1,6,13,4,0,8,0,11,9,0,10,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step131342 : Forces 14 118 14 [1,6,0,4,13,8,0,11,9,0,10,2,3] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step159892 : Forces 14 118 15 [1,6,0,4,0,8,13,11,9,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159893 : Forces 14 118 15 [1,6,14,4,0,8,13,11,9,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step180474 : Forces 14 118 17 [1,6,0,4,14,8,13,11,9,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180475 : Forces 14 118 17 [1,6,16,4,14,8,13,11,9,0,10,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step180476 : Forces 14 118 17 [1,6,0,4,14,8,13,11,9,16,10,2,3] [] Required := by
  refine collision 3 6 9 11 26 ?_
  decide +kernel

theorem step173367 : Forces 14 118 16 [1,6,0,4,14,8,13,11,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step180474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159894 : Forces 14 118 15 [1,6,0,4,14,8,13,11,9,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173367
  decide +kernel

theorem step159895 : Forces 14 118 15 [1,6,0,4,0,8,13,11,9,14,10,2,3] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step131343 : Forces 14 118 14 [1,6,0,4,0,8,13,11,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step159892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159893⟩, True.intro⟩, step159894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131344 : Forces 14 118 14 [1,6,0,4,0,8,0,11,9,13,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step83853 : Forces 14 118 13 [1,6,0,4,0,8,0,11,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step131340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131341⟩, True.intro⟩, step131342⟩, True.intro⟩, step131343⟩, True.intro⟩, True.intro⟩, step131344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45342 : Forces 14 118 12 [1,6,0,4,0,8,0,11,9,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step83853
  decide +kernel

theorem step45343 : Forces 14 118 12 [1,6,0,4,0,8,0,0,9,11,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step24487 : Forces 14 118 11 [1,6,0,4,0,8,0,0,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step45338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45339⟩, True.intro⟩, step45340⟩, True.intro⟩, step45341⟩, step45342⟩, True.intro⟩, step45343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13068 : Forces 14 118 10 [1,6,0,4,0,8,0,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step24481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24482⟩, True.intro⟩, step24483⟩, True.intro⟩, step24484⟩, step24485⟩, True.intro⟩, step24486⟩, step24487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13069 : Forces 14 118 10 [1,6,0,4,0,8,0,0,0,9,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d524e622394834518828c2),(1,p 0xd9ab51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step13070 : Forces 14 118 10 [1,6,0,4,0,8,0,0,0,0,9,2,3] [] Required := by
  refine priced 10000 [(526,p 0x6db55320e61e31482c418820c2),(1053,p 0x6d54d120e61a314824418820c2),(2632,p 0x1344739c294a)] ?_
  decide +kernel

theorem step6216 : Forces 14 118 9 [1,6,0,4,0,8,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13064⟩, True.intro⟩, step13065⟩, True.intro⟩, step13066⟩, step13067⟩, step13068⟩, step13069⟩, step13070⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
